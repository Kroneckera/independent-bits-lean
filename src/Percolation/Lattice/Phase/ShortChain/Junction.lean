/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.Continuity
public import Percolation.Lattice.Phase.ShortChain.BoxBound
public import Percolation.Lattice.Phase.ShortChain.JunctionFinite
public import Percolation.Lattice.Phase.ShortChain.Pivotal

/-!
# The gain at a junction

Outline: `GUIDE.md` §12.15a.

Let `x` and `y` be two distant sites of `ℤ^d` with `τ_p(0, x), τ_p(0, y) ≥ t`. The clusters of `-x`
and `y` hit a box of radius `r` around `0` with probabilities that are larger than `t` by a power
of `r`, because a cluster that reaches `0` has an arm there. If both of them hit the box, they are
joined near `0` with a conditional probability at least a negative power of `r`. By
`BernoulliCube.bernMeasure_real_le_add_sum_closed_pivotal` the probability that they are joined is
at least the probability of the two hits, up to an error from closed pivotal bonds, which is of the
order `R ^ (-1 / 2)` if `‖x‖, ‖y‖ > R`.

* `Lattice.le_measureReal_hit_box`: hitting a box.
* `Lattice.measureReal_hit_inter_hit_le`: two clusters that hit a box are joined.
* `Lattice.junction_gain`: the lower bound for `τ_p(0, x + y)`.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory

namespace Percolation.Lattice

variable {d n m r R : ℕ} {p : unitInterval} {x y a b : Site d} {ω : Bond d → Bool} {t : ℝ}

/-- A connection from `0` to `x` gives an arm of length `r - 1` at `0` and a connection from `x` to
the sphere of radius `r` through the bonds outside the box of radius `r - 1`. -/
private theorem conn_subset_arm_out (hr : 1 ≤ r) (hx : r < supNorm x) :
    {ω : Bond d → Bool | (network d).conn ω 0 x} ⊆
      {ω | ∃ u ∈ sphere d (r - 1), (network d).conn ω 0 u} ∩
        {ω | ∃ v ∈ sphere d r,
          (network d).conn ((network d).inside ((box d (r - 1) : Set (Site d))ᶜ) ω) x v} := by
  intro ω hω
  refine ⟨exists_mem_sphere_of_conn hω (by omega), ?_⟩
  set M := supNorm x
  let N : Site d → ℕ := fun v => M - min M (supNorm v)
  have hN : ∀ e, ∀ u ∈ (network d).members e, ∀ v ∈ (network d).members e, N v ≤ N u + 1 := by
    intro e u hu v hv
    have h1 := supNorm_le_add_one_of_mem hv hu
    dsimp only [N]
    omega
  obtain ⟨v, hv, hzv⟩ := Network.exists_conn_inside_of_le (G := network d) (N := N) hN
    (((network d).conn ω).symm' hω) (m := M - r) (by simp [N, M]) (by simp [N, M])
  have hvr : supNorm v = r := by
    dsimp only [N] at hv
    omega
  have hW : {w : Site d | N w ≤ M - r} = (box d (r - 1) : Set (Site d))ᶜ := by
    ext w
    simp only [Set.mem_ofPred_eq, N, Set.mem_compl_iff, Finset.mem_coe, mem_box]
    omega
  rw [hW] at hzv
  exact ⟨v, mem_sphere.2 hvr, hzv⟩

/-- The event that the sphere of radius `r` is reached from `x` through the bonds inside `W` is
measurable. -/
private theorem measurableSet_conn_inside_sphere (W : Set (Site d)) (r : ℕ) (x : Site d) :
    MeasurableSet
      {ω : Bond d → Bool | ∃ v ∈ sphere d r, (network d).conn ((network d).inside W ω) x v} := by
  have hEq : {ω : Bond d → Bool | ∃ v ∈ sphere d r, (network d).conn ((network d).inside W ω) x v} =
      ⋃ v ∈ sphere d r, {ω | (network d).conn ((network d).inside W ω) x v} := by
    ext ω
    simp
  rw [hEq]
  exact (sphere d r).measurableSet_biUnion fun v _ =>
    (network d).measurableSet_setOf_conn_inside W x v

/-- The event of `measurableSet_conn_inside_sphere` depends only on the bonds whose ends lie in
`W`. -/
private theorem dependsOn_conn_inside_sphere (W : Set (Site d)) (r : ℕ) (x : Site d) :
    DependsOn (· ∈ {ω : Bond d → Bool |
        ∃ v ∈ sphere d r, (network d).conn ((network d).inside W ω) x v})
      {e | ((network d).members e : Set (Site d)) ⊆ W} := fun ω ω' h =>
  propext <| exists_congr fun v => and_congr_right fun _ => by
    rw [(network d).dependsOn_inside W h]

/-- A connection to a distant site `z` consists of an arm at `0` and a disjoint connection from `z`
to the box of radius `r`. -/
theorem twoPoint_le_armProb_mul_hit (p : unitInterval) (hr : 1 ≤ r) (hx : r < supNorm x) :
    twoPoint p 0 x ≤ armProb d p (r - 1) *
      (law d p).real ((network d).hitEvent (box d r : Set (Site d)) x) := by
  have hdisj : Disjoint {e : Bond d | ((network d).members e : Set (Site d)) ⊆ box d (r - 1)}
      {e : Bond d | ((network d).members e : Set (Site d)) ⊆ (box d (r - 1) : Set (Site d))ᶜ} := by
    refine Set.disjoint_left.2 fun e h1 h2 => ?_
    have he : e.1 ∈ ((network d).members e : Set (Site d)) := by simp [members_network]
    exact h2 he (h1 he)
  have hprod : twoPoint p 0 x ≤ armProb d p (r - 1) *
      (law d p).real {ω | ∃ v ∈ sphere d r,
        (network d).conn ((network d).inside ((box d (r - 1) : Set (Site d))ᶜ) ω) x v} := by
    calc twoPoint p 0 x ≤ (law d p).real ({ω | ∃ u ∈ sphere d (r - 1), (network d).conn ω 0 u} ∩
          {ω | ∃ v ∈ sphere d r,
            (network d).conn ((network d).inside ((box d (r - 1) : Set (Site d))ᶜ) ω) x v}) :=
          measureReal_mono (conn_subset_arm_out hr hx)
      _ = armProb d p (r - 1) * (law d p).real {ω | ∃ v ∈ sphere d r,
            (network d).conn ((network d).inside ((box d (r - 1) : Set (Site d))ᶜ) ω) x v} := by
          rw [law_def, bernMeasure_inter_eq_mul_of_dependsOn (fun _ => p)
            (measurableSet_setOf_arm d (r - 1)) (measurableSet_conn_inside_sphere _ r x)
            (dependsOn_arm d (r - 1)) (dependsOn_conn_inside_sphere _ r x) hdisj]
          rfl
  have hAout_le : (law d p).real {ω | ∃ v ∈ sphere d r,
        (network d).conn ((network d).inside ((box d (r - 1) : Set (Site d))ᶜ) ω) x v} ≤
      (law d p).real ((network d).hitEvent (box d r : Set (Site d)) x) :=
    measureReal_mono fun ω ⟨v, hv, hzv⟩ =>
      ⟨v, Finset.mem_coe.2 (sphere_subset_box d r hv), Network.conn_of_conn_inside _ hzv⟩
  exact hprod.trans (mul_le_mul_of_nonneg_left hAout_le (armProb_nonneg d p (r - 1)))

/-- The numerical consequence of the product bound `t ≤ π(r - 1) q`: the probability `q` is at least
a power of the radius times `t`. -/
private theorem hit_box_of_armProb_mul_le (hd : 2 ≤ d) (hpc : p < criticalBias d) (ht : 0 < t)
    (hr : 2 ≤ r) {q : ℝ} (hq : t ≤ armProb d p (r - 1) * q) :
    1 / (2 * armConst d) * t * (r : ℝ) ^ (1 / (armExp d : ℝ)) ≤ q := by
  have harm_pos : 0 < armProb d p (r - 1) :=
    (armProb_nonneg d p (r - 1)).lt_of_ne' fun h0 => by
      rw [h0, zero_mul] at hq
      linarith
  have harm_pow : (r : ℝ) * armProb d p (r - 1) ^ armExp d ≤ 2 * (armConst d : ℝ) := by
    have hpc_bound : ((r - 1 : ℕ) : ℝ) * armProb d p (r - 1) ^ armExp d ≤ armConst d :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (armProb_nonneg d p (r - 1))
        (armProb_mono hpc.le (r - 1)) (armExp d)) (Nat.cast_nonneg _)).trans
        (mul_armProb_criticalBias_pow_le hd (r - 1))
    have hr2 : (r : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r ≤ 2 * (r - 1))
    calc (r : ℝ) * armProb d p (r - 1) ^ armExp d
        ≤ (2 * ((r - 1 : ℕ) : ℝ)) * armProb d p (r - 1) ^ armExp d :=
          mul_le_mul_of_nonneg_right hr2 (pow_nonneg harm_pos.le _)
      _ = 2 * (((r - 1 : ℕ) : ℝ) * armProb d p (r - 1) ^ armExp d) := by ring
      _ ≤ 2 * (armConst d : ℝ) := mul_le_mul_of_nonneg_left hpc_bound zero_le_two
  have hA_pos : (0 : ℝ) < armExp d := by exact_mod_cast armExp_pos d
  have hr1 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hC_ge1 : (1 : ℝ) ≤ armConst d := by exact_mod_cast one_le_armConst d
  have hA_ge1 : (1 : ℝ) ≤ armExp d := by exact_mod_cast armExp_pos d
  have harm_rpow : (r : ℝ) ^ (1 / (armExp d : ℝ)) * armProb d p (r - 1) ≤
      2 * (armConst d : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) harm_pow (by positivity : (0 : ℝ) ≤ 1 / armExp d)
    rw [Real.mul_rpow (Nat.cast_nonneg r) (pow_nonneg harm_pos.le _),
      ← Real.rpow_natCast (armProb d p (r - 1)), ← Real.rpow_mul harm_pos.le,
      mul_one_div_cancel hA_pos.ne', Real.rpow_one] at h1
    refine h1.trans ?_
    have hexp_le : (1 / (armExp d : ℝ)) ≤ 1 := (div_le_one hA_pos).2 hA_ge1
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le).trans_eq (Real.rpow_one _)
  have hinv_le : 1 / (2 * (armConst d : ℝ)) * (r : ℝ) ^ (1 / (armExp d : ℝ)) ≤
      (armProb d p (r - 1))⁻¹ := by
    rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    have h1 : (r : ℝ) ^ (1 / (armExp d : ℝ)) ≤
        2 * (armConst d : ℝ) * (armProb d p (r - 1))⁻¹ := by
      rw [le_mul_inv_iff₀ harm_pos]
      exact harm_rpow
    linarith
  calc 1 / (2 * armConst d) * t * (r : ℝ) ^ (1 / (armExp d : ℝ))
      = t * (1 / (2 * (armConst d : ℝ)) * (r : ℝ) ^ (1 / (armExp d : ℝ))) := by ring
    _ ≤ t * (armProb d p (r - 1))⁻¹ := mul_le_mul_of_nonneg_left hinv_le ht.le
    _ ≤ (armProb d p (r - 1) * q) * (armProb d p (r - 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hq (inv_nonneg.2 harm_pos.le)
    _ = q := by
      rw [mul_comm (armProb d p (r - 1)), mul_assoc, mul_inv_cancel₀ harm_pos.ne', mul_one]

/-- **Hitting a box** is more likely than hitting its centre by a power of the radius. -/
theorem le_measureReal_hit_box (hd : 2 ≤ d) (hpc : p < criticalBias d) (ht : 0 < t) (hr : 2 ≤ r)
    (hx : r < supNorm x) (htx : t ≤ twoPoint p 0 x) :
    1 / (2 * armConst d) * t * (r : ℝ) ^ (1 / (armExp d : ℝ)) ≤
      (law d p).real ((network d).hitEvent (box d r : Set (Site d)) x) :=
  hit_box_of_armProb_mul_le hd hpc ht hr
    (htx.trans (twoPoint_le_armProb_mul_hit p (by omega) hx))

/-- **Harris' inequality** on a finite cube for two increasing events. -/
private theorem bernProb_mul_le_inter_fin {κ : Type*} [Fintype κ] [DecidableEq κ]
    (q : κ → unitInterval) {A B : Set (κ → Bool)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    bernProb (fun i => (q i : ℝ)) A * bernProb (fun i => (q i : ℝ)) B ≤
      bernProb (fun i => (q i : ℝ)) (A ∩ B) := by
  have hcov := bernCov_nonneg (p := fun i => (q i : ℝ)) (fun i => (q i).property)
    hA.monotone_indicator_one hB.monotone_indicator_one
  rw [bernCov_indicator_one, sub_nonneg] at hcov
  exact hcov

/-- A bond of `boxBonds n 0` has its ends in the box of radius `n`. -/
private theorem supNorm_le_of_mem_boxBonds {e : Bond d} (he : e ∈ boxBonds n (0 : Site d)) :
    supNorm e.1 ≤ n := by
  have hmem : e.1 ∈ (network d).members e := by rw [members_network]; simp
  exact mem_box.1 (Finset.mem_coe.1 (mem_boxBonds_zero.1 he (Finset.mem_coe.2 hmem)))

/-- The connection probability inside a box, computed on the bonds of the box: it does not depend
on the configuration outside. -/
private theorem bernProb_patch_conn_inside (n : ℕ) (p : unitInterval) (ω : Bond d → Bool)
    (u v : Site d) :
    bernProb (fun _ : boxBonds n (0 : Site d) => (p : ℝ))
        {η | patch (boxBonds n (0 : Site d)) η ω ∈
          {ω' : Bond d → Bool | (network d).conn ((network d).inside (box d n) ω') u v}} =
      (network d).connProbIn (fun _ => p) (box d n) u v := by
  have hkey : ∀ ω' : Bond d → Bool, (network d).inside (box d n)
      (patch (boxBonds n (0 : Site d)) ((boxBonds n (0 : Site d)).restrict ω') ω) =
        (network d).inside (box d n) ω' := by
    intro ω'
    funext e
    by_cases he : e ∈ boxBonds n (0 : Site d)
    · have hsub : ((network d).members e : Set (Site d)) ⊆ box d n := mem_boxBonds_zero.1 he
      simp [Network.inside, patch_of_mem he, Finset.restrict, hsub]
    · have hns : ¬ ((network d).members e : Set (Site d)) ⊆ box d n :=
        fun h => he (mem_boxBonds_zero.2 h)
      simp [Network.inside, patch_of_notMem he, hns]
  rw [Network.connProbIn_def, ← bernMeasure_real_restrict_preimage (fun _ => p)
    (boxBonds n (0 : Site d))]
  exact congrArg (bernMeasure fun _ => p).real (Set.ext fun ω' =>
    iff_of_eq (congrArg (fun χ => (network d).conn χ u v) (hkey ω')))

/-- Two sites of the box of radius `r` are joined inside the box of radius `5 r` with a probability
at least `c p ^ d / (2 r + 1) ^ b`. -/
private theorem connProbIn_box_five_ge (hd : 0 < d) (hp : 0 < p)
    (hlam : invCorrLength d p * (2 * r : ℕ) ≤ 1) {u v : Site d} (hu : supNorm u ≤ r)
    (hv : supNorm v ≤ r) :
    (shortBoxConst d : ℝ) * (p : ℝ) ^ d / (2 * (r : ℝ) + 1) ^ shortChainExp d ≤
      (network d).connProbIn (fun _ => p) (box d (5 * r)) u v := by
  have hdiff : supNorm (v - u) ≤ 2 * r := by
    have := supNorm_sub_le v u
    omega
  have h := connProbIn_box_two_mul_ge hd hp hdiff hlam
  have htr := connProbIn_add_left p u (box d (2 * (2 * r)) : Set (Site d)) 0 (v - u)
  rw [add_zero, add_sub_cancel] at htr
  have hsub : (u + ·) '' (box d (2 * (2 * r)) : Set (Site d)) ⊆
      (box d (5 * r) : Set (Site d)) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Finset.mem_coe, mem_box] at hw ⊢
    dsimp only
    have := supNorm_add_le u w
    omega
  have hmono := (network d).connProbIn_mono_left (fun _ => p) hsub u v
  have e : (1 + ((2 * r : ℕ) : ℝ)) = 2 * (r : ℝ) + 1 := by push_cast; ring
  rw [e] at h
  exact h.trans (htr.symm.le.trans hmono)

/-- **Harris at a pair of sites of the box**: the rate of the event that `a` is joined to `u` and
`b` to `v` is at most the connection of `a` and `b`, since `u` and `v` are joined inside the box of
radius `5 r`. -/
private theorem junction_pair_mul_le (hd : 0 < d) (hp : 0 < p)
    (hlam : invCorrLength d p * (2 * r : ℕ) ≤ 1) {u v : Site d} (hu : supNorm u ≤ r)
    (hv : supNorm v ≤ r) (a b : Site d) (ω : Bond d → Bool) :
    (shortBoxConst d : ℝ) * (p : ℝ) ^ d / (2 * (r : ℝ) + 1) ^ shortChainExp d *
        bernProb (fun _ : boxBonds (5 * r) (0 : Site d) => (p : ℝ))
          {η | patch (boxBonds (5 * r) (0 : Site d)) η ω ∈
            {ω' : Bond d → Bool | (network d).conn ω' a u} ∩
              {ω' : Bond d → Bool | (network d).conn ω' b v}} ≤
      bernProb (fun _ : boxBonds (5 * r) (0 : Site d) => (p : ℝ))
        {η | patch (boxBonds (5 * r) (0 : Site d)) η ω ∈
          {ω' : Bond d → Bool | (network d).conn ω' a b}} := by
  have hq : IsBias (fun _ : boxBonds (5 * r) (0 : Site d) => (p : ℝ)) := fun _ => p.property
  have hA := isUpperSet_patch (boxBonds (5 * r) (0 : Site d))
    (((network d).isUpperSet_setOf_conn a u).inter
      ((network d).isUpperSet_setOf_conn b v)) ω
  have hC := isUpperSet_patch (boxBonds (5 * r) (0 : Site d))
    ((network d).isUpperSet_setOf_conn_inside (box d (5 * r) : Set (Site d)) u v) ω
  have hH := bernProb_mul_le_inter_fin (fun _ : boxBonds (5 * r) (0 : Site d) => p) hA hC
  have hCge := connProbIn_box_five_ge hd hp hlam hu hv
  rw [← bernProb_patch_conn_inside (5 * r) p ω u v] at hCge
  refine (mul_le_mul_of_nonneg_right hCge (bernProb_nonneg hq _)).trans
    ((le_of_eq (mul_comm _ _)).trans (hH.trans (bernProb_mono hq ?_)))
  rintro η ⟨⟨hau, hbv⟩, huv⟩
  exact ((network d).conn (patch (boxBonds (5 * r) (0 : Site d)) η ω)).trans' hau
    (((network d).conn (patch (boxBonds (5 * r) (0 : Site d)) η ω)).trans'
      ((network d).conn_of_conn_inside huv)
      (((network d).conn (patch (boxBonds (5 * r) (0 : Site d)) η ω)).symm' hbv))

/-- The conditional probability that the clusters of `a` and `b` are joined near `0` when both of
them hit the box of radius `r`. -/
theorem junctionRate_mul_le (hd : 0 < d) (hp : 0 < p) (hlam : invCorrLength d p * (2 * r : ℕ) ≤ 1)
    (a b : Site d) (ω : Bond d → Bool) :
    (shortBoxConst d : ℝ) * (p : ℝ) ^ d / (2 * r + 1 : ℝ) ^ (shortChainExp d + 2 * d) *
        bernProb (fun _ => (p : ℝ)) {η | patch (boxBonds (5 * r) (0 : Site d)) η ω ∈
          (network d).hitEvent (box d r : Set (Site d)) a ∩
            (network d).hitEvent (box d r : Set (Site d)) b} ≤
      bernProb (fun _ => (p : ℝ)) {η | patch (boxBonds (5 * r) (0 : Site d)) η ω ∈
        {ω | (network d).conn ω a b}} := by
  have hq : IsBias (fun _ : boxBonds (5 * r) (0 : Site d) => (p : ℝ)) := fun _ => p.property
  have hne : (box d r ×ˢ box d r).Nonempty := ⟨(0, 0), Finset.mem_product.2 ⟨by simp, by simp⟩⟩
  obtain ⟨uv, huv, hmax⟩ := (box d r ×ˢ box d r).exists_max_image (fun z : Site d × Site d =>
      bernProb (fun _ : boxBonds (5 * r) (0 : Site d) => (p : ℝ))
        {η | patch (boxBonds (5 * r) (0 : Site d)) η ω ∈
          {ω' : Bond d → Bool | (network d).conn ω' a z.1} ∩
            {ω' : Bond d → Bool | (network d).conn ω' b z.2}}) hne
  obtain ⟨hu, hv⟩ := Finset.mem_product.1 huv
  have hpair := junction_pair_mul_le hd hp hlam (mem_box.1 hu) (mem_box.1 hv) a b ω
  have hcover : bernProb (fun _ : boxBonds (5 * r) (0 : Site d) => (p : ℝ))
      {η | patch (boxBonds (5 * r) (0 : Site d)) η ω ∈
        (network d).hitEvent (box d r : Set (Site d)) a ∩
          (network d).hitEvent (box d r : Set (Site d)) b} ≤
      ∑ z ∈ box d r ×ˢ box d r, bernProb (fun _ : boxBonds (5 * r) (0 : Site d) => (p : ℝ))
        {η | patch (boxBonds (5 * r) (0 : Site d)) η ω ∈
          {ω' : Bond d → Bool | (network d).conn ω' a z.1} ∩
            {ω' : Bond d → Bool | (network d).conn ω' b z.2}} := by
    refine (bernProb_mono hq ?_).trans (bernProb_biUnion_le hq (box d r ×ˢ box d r) _)
    rintro η ⟨⟨y1, hy1, h1⟩, ⟨y2, hy2, h2⟩⟩
    exact Set.mem_iUnion₂.2 ⟨(y1, y2),
      Finset.mem_product.2 ⟨Finset.mem_coe.1 hy1, Finset.mem_coe.1 hy2⟩, ⟨h1, h2⟩⟩
  have hsum := Finset.sum_le_card_nsmul (box d r ×ˢ box d r) _ _ hmax
  have hL := hcover.trans (hsum.trans (le_of_eq (nsmul_eq_mul _ _)))
  have hcard : (((box d r ×ˢ box d r).card : ℕ) : ℝ) = (2 * (r : ℝ) + 1) ^ (2 * d) := by
    rw [Finset.card_product, card_box, ← pow_add, ← two_mul]
    push_cast
    ring
  have hsb : (0 : ℝ) ≤ shortBoxConst d := (Rat.cast_pos.2 (shortBoxConst_pos hd)).le
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hK0 : 0 ≤ (shortBoxConst d : ℝ) * (p : ℝ) ^ d /
      (2 * r + 1 : ℝ) ^ (shortChainExp d + 2 * d) :=
    div_nonneg (mul_nonneg hsb (pow_nonneg hp0 _)) (pow_nonneg (by positivity) _)
  have hKc : (shortBoxConst d : ℝ) * (p : ℝ) ^ d / (2 * r + 1 : ℝ) ^ (shortChainExp d + 2 * d) *
      (((box d r ×ˢ box d r).card : ℕ) : ℝ) =
        (shortBoxConst d : ℝ) * (p : ℝ) ^ d / (2 * (r : ℝ) + 1) ^ shortChainExp d := by
    rw [hcard, pow_add]
    field_simp
  calc _ ≤ (shortBoxConst d : ℝ) * (p : ℝ) ^ d / (2 * r + 1 : ℝ) ^ (shortChainExp d + 2 * d) *
          (((box d r ×ˢ box d r).card : ℕ) : ℝ) *
          bernProb (fun _ : boxBonds (5 * r) (0 : Site d) => (p : ℝ))
            {η | patch (boxBonds (5 * r) (0 : Site d)) η ω ∈
              {ω' : Bond d → Bool | (network d).conn ω' a uv.1} ∩
                {ω' : Bond d → Bool | (network d).conn ω' b uv.2}} := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hL hK0
    _ = (shortBoxConst d : ℝ) * (p : ℝ) ^ d / (2 * (r : ℝ) + 1) ^ shortChainExp d *
          bernProb (fun _ : boxBonds (5 * r) (0 : Site d) => (p : ℝ))
            {η | patch (boxBonds (5 * r) (0 : Site d)) η ω ∈
              {ω' : Bond d → Bool | (network d).conn ω' a uv.1} ∩
                {ω' : Bond d → Bool | (network d).conn ω' b uv.2}} := by
        rw [← hKc]
    _ ≤ _ := hpair

/-- **Two clusters that hit a box are joined** up to an error given by closed pivotal bonds. -/
theorem measureReal_hit_inter_hit_le (hd : 0 < d) (hp : 0 < p)
    (hlam : invCorrLength d p * (2 * r : ℕ) ≤ 1) (a b : Site d) :
    (law d p).real ((network d).hitEvent (box d r : Set (Site d)) a ∩
        (network d).hitEvent (box d r : Set (Site d)) b) ≤
      twoPoint p a b + (2 * r + 1 : ℝ) ^ (shortChainExp d + 2 * d) /
        ((shortBoxConst d : ℝ) * (p : ℝ) ^ d) *
          ∑ e ∈ boxBonds (5 * r) (0 : Site d), (law d p).real (closedPivotal a b e) := by
  have hsb : (0 : ℝ) < shortBoxConst d := Rat.cast_pos.2 (shortBoxConst_pos hd)
  have hp0 : (0 : ℝ) < p := Subtype.coe_lt_coe.2 hp
  have hc : 0 < (shortBoxConst d : ℝ) * (p : ℝ) ^ d / (2 * r + 1 : ℝ) ^ (shortChainExp d + 2 * d) :=
    div_pos (mul_pos hsb (pow_pos hp0 _)) (pow_pos (by positivity) _)
  have key := bernMeasure_real_le_add_sum_closed_pivotal (fun _ => p)
    (boxBonds (5 * r) (0 : Site d))
    (((network d).measurableSet_hitEvent _ a).inter ((network d).measurableSet_hitEvent _ b))
    ((network d).measurableSet_setOf_conn a b) ((network d).isUpperSet_setOf_conn a b) hc
    (fun ω => junctionRate_mul_le hd hp hlam a b ω)
  rw [inv_div] at key
  rw [twoPoint_def, law_def]
  exact key

/-- The coefficient of the error term at a junction, before the factor `R ^ (-1 / 2)`. -/
private theorem junction_coeff_le (hd : 0 < d) (hp : 1 / (4 * d : ℝ) ≤ p) (hr : 1 ≤ r) :
    (2 * (r : ℝ) + 1) ^ (shortChainExp d + 2 * d) / ((shortBoxConst d : ℝ) * (p : ℝ) ^ d) *
        ((d : ℝ) * (10 * (r : ℝ) + 1) ^ d * (shortPivotalConst d : ℝ)) ≤
      (shortJunctionErr d : ℝ) * (r : ℝ) ^ (shortChainExp d + 3 * d) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h4d : (0 : ℝ) < 4 * d := mul_pos (by norm_num) hdR
  have hpd : (0 : ℝ) < p := lt_of_lt_of_le (div_pos one_pos h4d) hp
  have hsb : (0 : ℝ) ≤ shortBoxConst d := (Rat.cast_pos.2 (shortBoxConst_pos hd)).le
  have hP : (0 : ℝ) ≤ shortPivotalConst d := (Rat.cast_pos.2 (shortPivotalConst_pos hd)).le
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (2 * (r : ℝ) + 1) ^ (shortChainExp d + 2 * d) ≤
      3 ^ (shortChainExp d + 2 * d) * (r : ℝ) ^ (shortChainExp d + 2 * d) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h2 : (10 * (r : ℝ) + 1) ^ d ≤ 11 ^ d * (r : ℝ) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h3 : 1 / (p : ℝ) ^ d ≤ (4 * d : ℝ) ^ d := by
    have h4 : 1 ≤ 4 * (d : ℝ) * p := by
      have := (div_le_iff₀ h4d).1 hp
      linarith
    rw [div_le_iff₀ (pow_pos hpd d), ← mul_pow]
    exact one_le_pow₀ h4
  have hrpow : (r : ℝ) ^ (shortChainExp d + 3 * d) =
      (r : ℝ) ^ (shortChainExp d + 2 * d) * (r : ℝ) ^ d := by
    rw [← pow_add]
    congr 1
    ring
  rw [shortJunctionErr_def, hrpow]
  push_cast
  calc (2 * (r : ℝ) + 1) ^ (shortChainExp d + 2 * d) / ((shortBoxConst d : ℝ) * (p : ℝ) ^ d) *
        ((d : ℝ) * (10 * (r : ℝ) + 1) ^ d * (shortPivotalConst d : ℝ))
      = (2 * (r : ℝ) + 1) ^ (shortChainExp d + 2 * d) * (1 / (p : ℝ) ^ d) *
        ((d : ℝ) * (10 * (r : ℝ) + 1) ^ d * (shortPivotalConst d : ℝ) / shortBoxConst d) := by
        ring
    _ ≤ (3 ^ (shortChainExp d + 2 * d) * (r : ℝ) ^ (shortChainExp d + 2 * d)) *
          (4 * (d : ℝ)) ^ d *
          ((d : ℝ) * (11 ^ d * (r : ℝ) ^ d) * (shortPivotalConst d : ℝ) / shortBoxConst d) := by
        gcongr
    _ = _ := by ring

/-- The error term at a junction. -/
theorem junction_error_le (hd : 0 < d) (hp : 1 / (4 * d : ℝ) ≤ p) (hr : 1 ≤ r) (hR : 20 * r ≤ R)
    (ha : R < supNorm a) (hb : R < supNorm b) :
    (2 * r + 1 : ℝ) ^ (shortChainExp d + 2 * d) / ((shortBoxConst d : ℝ) * (p : ℝ) ^ d) *
        ∑ e ∈ boxBonds (5 * r) (0 : Site d), (law d p).real (closedPivotal a b e) ≤
      (shortJunctionErr d : ℝ) * (r : ℝ) ^ (shortChainExp d + 3 * d) *
        (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hterm : ∀ e ∈ boxBonds (5 * r) (0 : Site d),
      (law d p).real (closedPivotal a b e) ≤ shortPivotalConst d * (R : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro e he
    exact measureReal_closedPivotal_le hd hp (by omega) ha hb
      ((Nat.le_div_iff_mul_le (by norm_num)).2
        (by have := supNorm_le_of_mem_boxBonds he; omega))
  have hcard : ((boxBonds (5 * r) (0 : Site d)).card : ℝ) ≤
      (d : ℝ) * (10 * (r : ℝ) + 1) ^ d := by
    have h := card_boxBonds_zero_le d (5 * r)
    rw [show 2 * (5 * r) + 1 = 10 * r + 1 by ring] at h
    exact_mod_cast h
  have hsum := Finset.sum_le_card_nsmul (boxBonds (5 * r) (0 : Site d)) _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have hsb : (0 : ℝ) ≤ shortBoxConst d := (Rat.cast_pos.2 (shortBoxConst_pos hd)).le
  have hp0 : (0 : ℝ) ≤ p := p.property.1
  have hC0 : 0 ≤ (2 * (r : ℝ) + 1) ^ (shortChainExp d + 2 * d) /
      ((shortBoxConst d : ℝ) * (p : ℝ) ^ d) :=
    div_nonneg (pow_nonneg (by positivity) _) (mul_nonneg hsb (pow_nonneg hp0 _))
  have hP : (0 : ℝ) ≤ shortPivotalConst d := (Rat.cast_pos.2 (shortPivotalConst_pos hd)).le
  have hR0 : (0 : ℝ) ≤ (R : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc _ ≤ (2 * (r : ℝ) + 1) ^ (shortChainExp d + 2 * d) /
          ((shortBoxConst d : ℝ) * (p : ℝ) ^ d) *
          (((boxBonds (5 * r) (0 : Site d)).card : ℝ) *
            (shortPivotalConst d * (R : ℝ) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum hC0
    _ ≤ (2 * (r : ℝ) + 1) ^ (shortChainExp d + 2 * d) /
          ((shortBoxConst d : ℝ) * (p : ℝ) ^ d) *
          (((d : ℝ) * (10 * (r : ℝ) + 1) ^ d) *
            (shortPivotalConst d * (R : ℝ) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (mul_nonneg hP hR0)) hC0
    _ = ((2 * (r : ℝ) + 1) ^ (shortChainExp d + 2 * d) /
          ((shortBoxConst d : ℝ) * (p : ℝ) ^ d) *
          ((d : ℝ) * (10 * (r : ℝ) + 1) ^ d * (shortPivotalConst d : ℝ))) *
          (R : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ ((shortJunctionErr d : ℝ) * (r : ℝ) ^ (shortChainExp d + 3 * d)) *
          (R : ℝ) ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (junction_coeff_le hd hp hr) hR0

/-- **The gain at a junction.** Let `‖x‖, ‖y‖ > R ≥ 20 r` and `λ R ≤ 1`. If `τ_p(0, x)` and
`τ_p(0, y)` are at least `t`, then `τ_p(0, x + y)` is at least `t²` times a power of `r`, up to an
error of the order `R ^ (-1 / 2)`. -/
theorem junction_gain (hd : 2 ≤ d) (hp : 1 / (4 * d : ℝ) ≤ p) (hpc : p < criticalBias d)
    (ht : 0 < t) (hr : 2 ≤ r) (hR : 20 * r ≤ R) (hlam : invCorrLength d p * R ≤ 1)
    (hx : R < supNorm x) (hy : R < supNorm y) (htx : t ≤ twoPoint p 0 x)
    (hty : t ≤ twoPoint p 0 y) :
    (shortJunctionBase d : ℝ) * t ^ 2 * (r : ℝ) ^ (2 / (armExp d : ℝ)) -
        (shortJunctionErr d : ℝ) * (r : ℝ) ^ (shortChainExp d + 3 * d) *
          (R : ℝ) ^ (-(1 / 2 : ℝ)) ≤ twoPoint p 0 (x + y) := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le (div_pos one_pos (mul_pos (by norm_num) hdR)) hp
  have hpos : (0 : unitInterval) < p := Subtype.coe_lt_coe.1 hp0
  have hxa : R < supNorm (-x) := by rw [supNorm_neg]; exact hx
  have ha := le_measureReal_hit_box (x := -x) hd hpc ht hr (by omega)
    (by rw [twoPoint_zero_neg]; exact htx)
  have hb := le_measureReal_hit_box (x := y) hd hpc ht hr (by omega) hty
  have hboth : (law d p).real ((network d).hitEvent (box d r : Set (Site d)) (-x)) *
      (law d p).real ((network d).hitEvent (box d r : Set (Site d)) y) ≤
        (law d p).real ((network d).hitEvent (box d r : Set (Site d)) (-x) ∩
          (network d).hitEvent (box d r : Set (Site d)) y) :=
    mul_le_bernMeasure_inter (fun _ => p) ((network d).isUpperSet_hitEvent _ _)
      ((network d).isUpperSet_hitEvent _ _) ((network d).measurableSet_hitEvent _ _)
      ((network d).measurableSet_hitEvent _ _)
  have hA0 : (0 : ℝ) < armConst d := Rat.cast_pos.2 (lt_of_lt_of_le zero_lt_one
    (by exact_mod_cast one_le_armConst d))
  have hnn : (0 : ℝ) ≤ 1 / (2 * armConst d) * t * (r : ℝ) ^ (1 / (armExp d : ℝ)) :=
    mul_nonneg (mul_nonneg (by positivity) ht.le) (Real.rpow_nonneg (by positivity) _)
  have hprod := (mul_le_mul ha hb hnn (hnn.trans ha)).trans hboth
  have hsq : (r : ℝ) ^ (2 / (armExp d : ℝ)) =
      (r : ℝ) ^ (1 / (armExp d : ℝ)) * (r : ℝ) ^ (1 / (armExp d : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  have hbase : (shortJunctionBase d : ℝ) * t ^ 2 * (r : ℝ) ^ (2 / (armExp d : ℝ)) =
      (1 / (2 * armConst d) * t * (r : ℝ) ^ (1 / (armExp d : ℝ))) *
        (1 / (2 * armConst d) * t * (r : ℝ) ^ (1 / (armExp d : ℝ))) := by
    rw [hsq, shortJunctionBase_def]
    push_cast
    ring
  have hlam' : invCorrLength d p * ((2 * r : ℕ) : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show 2 * r ≤ R by omega))
      (invCorrLength_nonneg d p)).trans hlam
  have hJ := measureReal_hit_inter_hit_le hd0 hpos hlam' (-x) y
  have hE := junction_error_le hd0 hp (by omega) hR hxa hy
  have hτ : twoPoint p (-x) y = twoPoint p 0 (x + y) := by
    rw [twoPoint_eq_zero_sub, sub_neg_eq_add, add_comm]
  rw [hτ] at hJ
  linarith

end Percolation.Lattice
