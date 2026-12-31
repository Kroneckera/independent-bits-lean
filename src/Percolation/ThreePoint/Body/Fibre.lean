/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Body.Moves

/-!
# Over one point the body of bond laws is an interval

Fix the three connection probabilities `P` of three terminals, with `P` in the open base. Among the
laws of the body over `P` there is the law of the star with the arms `starArm P i`.

* `segment_starLaw_subset_bondClosure`, `segment_starLaw_subset_bondLaws`: **the straight segment**
  from a law `μ` over `P` to this star consists of laws of the body, and of laws of finite networks
  if `μ` is one.
* `ordConnected_setOf_lawOver_mem_bondClosure`, `ordConnected_setOf_lawOver_mem_bondLaws`: hence the
  heights `w` with `lawOver P w` in the body form an interval, and so do the heights of the laws of
  finite networks. Both intervals contain `starHeight P`.

The proof joins `μ` with three new edges of probabilities `r` between the terminals and hangs the
terminals on pendant edges that bring the law back over `P`. This is possible for the `r` at which
no star coordinate has fallen. The height of the result is a continuous function of these `r`. Among
those for which the height has not yet passed a given value `w` take one with the largest sum of
entries. If its height is not `w`, either some entry is one, and then the result is the star, or the
sum can be increased (`exists_eventually_starArm_lt`).

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on the body of road
laws.
-/

@[expose] public section

open Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation

variable {P : Fin 3 → ℝ} {μ : Setoid (Fin 3) → ℝ}

/-- The probabilities `r` of three new edges between the terminals after which no star coordinate of
`μ` has fallen. -/
private def admissible (μ : Setoid (Fin 3) → ℝ) : Set (Fin 3 → ℝ) :=
  {r | (∀ i, r i ∈ Set.Icc 0 1) ∧
    ∀ i, starArm (pairProb μ) i ≤ starArm (pairProb (lawJoin μ (triangleLaw r))) i}

/-- The star coordinates after three new edges depend continuously on their probabilities. -/
private theorem continuousOn_starArm_lawJoin (hμ : ∑ π, μ π = 1) (h0 : ∀ π, 0 < μ π) (i : Fin 3) :
    ContinuousOn (fun r => starArm (pairProb (lawJoin μ (triangleLaw r))) i)
      {r | ∀ i, r i ∈ Set.Icc 0 1} := by
  intro r hr
  have hc : Continuous fun r => pairProb (lawJoin μ (triangleLaw r)) :=
    continuous_pairProb.comp (continuous_lawJoin_triangleLaw.comp (by fun_prop :
      Continuous fun r : Fin 3 → ℝ => (r, μ)))
  refine (ContinuousAt.comp (g := fun P => starArm P i) (continuousAt_starArm ?_)
    hc.continuousAt).continuousWithinAt
  exact ((add_pos (h0 _) (h0 _)).trans_le
    (pairProb_le_pairProb_lawJoin hμ (fun π => (h0 π).le) hr i)).ne'

private theorem isCompact_admissible (hμ : ∑ π, μ π = 1) (h0 : ∀ π, 0 < μ π) :
    IsCompact (admissible μ) := by
  have hcube : IsCompact {r : Fin 3 → ℝ | ∀ i, r i ∈ Set.Icc 0 1} := by
    simpa [Set.pi] using isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := 1)
  have h : admissible μ = ⋂ i, {r ∈ {r : Fin 3 → ℝ | ∀ i, r i ∈ Set.Icc 0 1} |
      starArm (pairProb μ) i ≤ starArm (pairProb (lawJoin μ (triangleLaw r))) i} := by
    ext r
    simp only [admissible, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h i => ⟨h.1, h.2 i⟩, fun h => ⟨(h 0).1, fun i => (h i).2⟩⟩
  rw [h]
  refine hcube.of_isClosed_subset (isClosed_iInter fun i => ?_) fun r hr =>
    (Set.mem_iInter.1 hr 0).1
  exact hcube.isClosed.isClosed_le continuousOn_const (continuousOn_starArm_lawJoin hμ h0 i)

/-- **We can go on until some entry is one.** A continuous function on the admissible `r` that is
nonpositive at `0` and nonnegative at every `r` with an entry `1` has a zero. -/
private theorem exists_admissible_eq_zero (hμ : μ ∈ bondClosure (Fin 3)) (h0 : ∀ π, 0 < μ π)
    {g : (Fin 3 → ℝ) → ℝ} (hg : ContinuousOn g (admissible μ)) (hg0 : g 0 ≤ 0)
    (hg1 : ∀ r ∈ admissible μ, (∃ i, r i = 1) → 0 ≤ g r) : ∃ r ∈ admissible μ, g r = 0 := by
  have hsum := sum_eq_one_of_mem_bondClosure hμ
  have hcomp := isCompact_admissible hsum h0
  -- take an admissible `r` with `g r ≤ 0` and the largest sum of entries
  have hK : IsCompact {r ∈ admissible μ | g r ≤ 0} :=
    hcomp.of_isClosed_subset (hcomp.isClosed.isClosed_le hg continuousOn_const) fun r hr => hr.1
  have h0K : (0 : Fin 3 → ℝ) ∈ {r ∈ admissible μ | g r ≤ 0} :=
    ⟨⟨fun i => ⟨le_rfl, zero_le_one⟩, fun i => by rw [lawJoin_triangleLaw_zero]⟩, hg0⟩
  obtain ⟨r, ⟨hr, hgr⟩, hmax⟩ := hK.exists_isMaxOn ⟨0, h0K⟩
    (f := fun r : Fin 3 → ℝ => ∑ i, r i) (by fun_prop)
  refine ⟨r, hr, hgr.antisymm (not_lt.1 fun hlt => ?_)⟩
  have hr1 : ∀ i, r i < 1 := fun i => (hr.1 i).2.lt_of_ne fun h => (hg1 r hr ⟨i, h⟩).not_gt hlt
  -- otherwise three more edges raise all star coordinates
  have hν := lawJoin_triangleLaw_mem_bondClosure hr.1 hμ
  obtain ⟨ρ, hρ, hev⟩ := exists_eventually_starArm_lt hν
    (lawJoin_triangleLaw_pos hμ h0 fun i => ⟨(hr.1 i).1, hr1 i⟩)
  set s : ℝ → Fin 3 → ℝ := fun ε i => 1 - (1 - r i) * (1 - (ε • ρ) i) with hs
  have hjoin : ∀ ε, lawJoin (lawJoin μ (triangleLaw r)) (triangleLaw (ε • ρ)) =
      lawJoin μ (triangleLaw (s ε)) := fun ε => by
    rw [lawJoin_assoc, lawJoin_triangleLaw_triangleLaw]
  have hcs : Tendsto s (𝓝[>] 0) (𝓝 r) := by
    have h : Continuous s := by
      simp only [hs, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h2 : s 0 = r := funext fun i => by simp [hs]
    rwa [h2] at h1
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, s ε i ≤ 1 := eventually_all.2 fun i =>
    ((continuous_apply i).continuousAt.tendsto.comp hcs).eventually_le_const (hr1 i)
  have hadm : ∀ᶠ ε : ℝ in 𝓝[>] 0, s ε ∈ admissible μ ∧ s ε ≠ r ∧ ∀ i, r i ≤ s ε i := by
    filter_upwards [hev, hsmall, self_mem_nhdsWithin] with ε h1 h2 hε
    have hε : (0 : ℝ) < ε := hε
    have hle : ∀ i, r i ≤ s ε i := fun i => by
      have h := mul_nonneg (sub_nonneg.2 (hr1 i).le) (mul_nonneg hε.le (hρ i))
      simp only [hs, Pi.smul_apply, smul_eq_mul]
      linarith
    simp only [hjoin] at h1
    refine ⟨⟨fun i => ⟨(hr.1 i).1.trans (hle i), h2 i⟩, fun i => (hr.2 i).trans (h1 i).le⟩,
      fun h => ?_, hle⟩
    exact (h1 0).ne (by rw [h])
  have hgs : ∀ᶠ ε : ℝ in 𝓝[>] 0, g (s ε) < 0 :=
    ((hg r hr).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hcs, hadm.mono fun ε h =>
      h.1⟩)).eventually_lt_const hlt
  obtain ⟨ε, ⟨h1, hne, hle⟩, h2⟩ := (hadm.and hgs).exists
  have hsum_le : ∑ i, s ε i ≤ ∑ i, r i := hmax ⟨h1, h2.le⟩
  exact hne (funext fun i => ((sum_eq_sum_iff_of_le fun i _ => hle i).1
    ((sum_le_sum fun i _ => hle i).antisymm hsum_le) i (mem_univ i)).symm)

/-- **All heights up to the star.** Let `μ` be a law of the body over a point `P` of the open base,
and let `w` lie between its height and the height of the star over `P`. Then the law over `P` with
the height `w` arises from `μ` by adding three edges between the terminals and hanging each terminal
on a pendant edge. -/
theorem exists_hangAll_lawJoin_eq_lawOver (hμ : μ ∈ bondClosure (Fin 3))
    (hP : pairProb μ ∈ openBodyBase) {w : ℝ}
    (hw : w ∈ Set.uIcc (μ ⊤) (starHeight (pairProb μ))) :
    ∃ r τ : Fin 3 → ℝ, (∀ i, r i ∈ Set.Icc 0 1) ∧ (∀ i, τ i ∈ Set.Icc 0 1) ∧
      hangAll τ (lawJoin μ (triangleLaw r)) = lawOver (pairProb μ) w := by
  have h0 := (pairProb_mem_openBodyBase_iff hμ).1 hP
  have hsum := sum_eq_one_of_mem_bondClosure hμ
  have hP0 : ∀ i, 0 < pairProb μ i := fun i => (hP i).1.1
  have hS := starHeight_pos hP0
  have hr0 : ∀ r ∈ admissible μ, ∀ i, 0 < pairProb (lawJoin μ (triangleLaw r)) i := fun r hr i =>
    (hP0 i).trans_le (pairProb_le_pairProb_lawJoin hsum (fun π => (h0 π).le) hr.1 i)
  -- the height after the two moves
  set h : (Fin 3 → ℝ) → ℝ := fun r => starHeight (pairProb μ) *
    (lawJoin μ (triangleLaw r) ⊤ / starHeight (pairProb (lawJoin μ (triangleLaw r)))) with hh
  have hcont : ContinuousOn h (admissible μ) := by
    have hc : Continuous fun r => lawJoin μ (triangleLaw r) :=
      continuous_lawJoin_triangleLaw.comp (by fun_prop : Continuous fun r : Fin 3 → ℝ => (r, μ))
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun r hr =>
      (starHeight_pos (hr0 r hr)).ne')
    · exact ((continuous_apply ⊤).comp hc).continuousOn
    · exact (continuous_starHeight.comp (continuous_pairProb.comp hc)).continuousOn
  have hh0 : h 0 = μ ⊤ := by
    simp only [hh, lawJoin_triangleLaw_zero]
    exact mul_div_cancel₀ _ hS.ne'
  -- an entry `1` leads to the star
  have hh1 : ∀ r ∈ admissible μ, (∃ i, r i = 1) → h r = starHeight (pairProb μ) := by
    rintro r hr ⟨i, hi⟩
    have hz := (notMem_openBodyBase_of_eq_zero (lawJoin_triangleLaw_mem_bondClosure hr.1 hμ)
      ⟨⊥, by rw [lawJoin_apply_bot, triangleLaw_bot,
        prod_eq_zero (mem_univ i) (by rw [hi, sub_self]), mul_zero]⟩).2
    simp only [hh]
    rw [hz, div_self (starHeight_pos (hr0 r hr)).ne', mul_one]
  obtain ⟨r, hr, hrw⟩ : ∃ r ∈ admissible μ, h r = w := by
    rcases Set.mem_uIcc.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨r, hr, h⟩ := exists_admissible_eq_zero hμ h0 (g := fun r => h r - w)
        (hcont.sub continuousOn_const) (by rw [hh0]; linarith)
        fun r hr hi => by rw [hh1 r hr hi]; linarith
      exact ⟨r, hr, sub_eq_zero.1 h⟩
    · obtain ⟨r, hr, h⟩ := exists_admissible_eq_zero hμ h0 (g := fun r => w - h r)
        (continuousOn_const.sub hcont) (by rw [hh0]; linarith)
        fun r hr hi => by rw [hh1 r hr hi]; linarith
      exact ⟨r, hr, (sub_eq_zero.1 h).symm⟩
  refine ⟨r, fun i => starArm (pairProb μ) i / starArm (pairProb (lawJoin μ (triangleLaw r))) i,
    hr.1, fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (div_pos (starArm_pos hP0 i) (starArm_pos (hr0 r hr) i)).le
  · exact div_le_one_of_le₀ (hr.2 i) (starArm_pos (hr0 r hr) i).le
  · rw [hangAll_starArm_div (by rw [sum_lawJoin, hsum, sum_triangleLaw, mul_one]) (hr0 r hr) hP0,
      ← hrw]

/-- **The curve to the star, in the body.** Let `μ` be a law of the body over a point of the open
base. Every law on the straight segment from `μ` to the star with the same connection probabilities
belongs to the body. All laws on the segment lie over this point (`segment_lawOver`). -/
theorem segment_starLaw_subset_bondClosure (hμ : μ ∈ bondClosure (Fin 3))
    (hP : pairProb μ ∈ openBodyBase) :
    segment ℝ μ (starLaw (starArm (pairProb μ))) ⊆ bondClosure (Fin 3) := by
  rw [starLaw_starArm fun i => (hP i).1.1,
    ← congrArg (segment ℝ · _) (lawOver_pairProb (sum_eq_one_of_mem_bondClosure hμ)),
    segment_lawOver]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨r, τ, hr, hτ, h⟩ := exists_hangAll_lawJoin_eq_lawOver hμ hP hw
  rw [← h]
  exact hangAll_mem_bondClosure hτ (lawJoin_triangleLaw_mem_bondClosure hr hμ)

/-- **The curve to the star, for finite networks.** If `μ` is the law of a bond network and lies
over a point of the open base, every law on the straight segment from `μ` to the star with the same
connection probabilities is the law of a bond network. -/
theorem segment_starLaw_subset_bondLaws (hμ : μ ∈ bondLaws (Fin 3))
    (hP : pairProb μ ∈ openBodyBase) :
    segment ℝ μ (starLaw (starArm (pairProb μ))) ⊆ bondLaws (Fin 3) := by
  have hμ' := bondLaws_subset_bondClosure _ hμ
  rw [starLaw_starArm fun i => (hP i).1.1,
    ← congrArg (segment ℝ · _) (lawOver_pairProb (sum_eq_one_of_mem_bondClosure hμ')),
    segment_lawOver]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨r, τ, hr, hτ, h⟩ := exists_hangAll_lawJoin_eq_lawOver hμ' hP hw
  rw [← h]
  exact hangAll_mem_bondLaws hτ (lawJoin_triangleLaw_mem_bondLaws hr hμ)

/-- A set of real numbers that contains with every number the interval to a fixed number `s` is an
interval. -/
private theorem ordConnected_of_uIcc_subset {A : Set ℝ} {s : ℝ}
    (h : ∀ v ∈ A, Set.uIcc v s ⊆ A) : A.OrdConnected := by
  refine Set.ordConnected_of_uIcc_subset_left (x := s) fun v hv => ?_
  rw [Set.uIcc_comm]
  exact h v hv

/-- **Over one point the body is an interval.** For `P` in the open base the heights of the laws of
the body over `P` form an interval. It contains `starHeight P`, by
`lawOver_starHeight_mem_bondLaws`. -/
theorem ordConnected_setOf_lawOver_mem_bondClosure (hP : P ∈ openBodyBase) :
    {w | lawOver P w ∈ bondClosure (Fin 3)}.OrdConnected := by
  refine ordConnected_of_uIcc_subset (s := starHeight P) fun v hv w hw => ?_
  have h := segment_starLaw_subset_bondClosure (μ := lawOver P v) hv (by rwa [pairProb_lawOver])
  rw [pairProb_lawOver, starLaw_starArm fun i => (hP i).1.1, segment_lawOver] at h
  exact h ⟨w, hw, rfl⟩

/-- **Over one point the finite networks fill an interval.** For `P` in the open base the heights of
the laws of bond networks over `P` form an interval. It contains `starHeight P`, by
`lawOver_starHeight_mem_bondLaws`. -/
theorem ordConnected_setOf_lawOver_mem_bondLaws (hP : P ∈ openBodyBase) :
    {w | lawOver P w ∈ bondLaws (Fin 3)}.OrdConnected := by
  refine ordConnected_of_uIcc_subset (s := starHeight P) fun v hv w hw => ?_
  have h := segment_starLaw_subset_bondLaws (μ := lawOver P v) hv (by rwa [pairProb_lawOver])
  rw [pairProb_lawOver, starLaw_starArm fun i => (hP i).1.1, segment_lawOver] at h
  exact h ⟨w, hw, rfl⟩

end Percolation
