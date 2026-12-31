/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Body.Fibre
public import Percolation.ThreePoint.Body.Triangle
public import Percolation.ThreePoint.StarRatio.Basic

/-!
# Floor and roof of the body of bond laws

The body `bondClosure (Fin 3)` is the closed set of all limits of laws of bond networks on three
terminals. A law is given by the point `P = pairProb μ` of its three connection probabilities and by
its height `w = μ ⊤`, the probability that all three terminals are joined. Let `bodyFloor P` and
`bodyRoof P` be the least and the largest height of a law of the body over `P`.

**Floor and roof** (`bondClosure_eq_setOf_floor_roof`, `floor_and_roof`):

* a law belongs to the body if and only if it lies over the base `bodyBase` and between floor and
  roof (`mem_bondClosure_iff`), and floor and roof are continuous on the base
  (`continuousOn_bodyFloor`, `continuousOn_bodyRoof`);
* outside the open base floor and roof are both the height of the star (`bodyFloor_eq_starHeight`,
  `bodyRoof_eq_starHeight`);
* over the open base the floor is the smaller of the heights of the star and of the triangle
  (`bodyFloor_eq_min`), and the roof lies strictly above both and strictly below the least
  connection probability (`starHeight_lt_bodyRoof`, `triangleHeight_lt_bodyRoof`,
  `bodyRoof_lt_pairProb`);
* over the open base every law of the body below the roof is the law of a finite network
  (`lawOver_mem_bondLaws_of_lt_bodyRoof`).

For three equal connection probabilities `p` the heights form a closed interval that contains
`p ^ (3 / 2)` (`setOf_lawOver_const_mem_bondClosure`).

**Proof.** Over one point the body is an interval (`Body/Fibre`). Continuity and the density of
finite networks over a fixed point follow by repairing the base point (`Body/Moves`). The floor is
the inequality `I₀ * I₁ * I₂ ≤ o ^ 2` or `P₀₁ * P₀₂ * P₁₂ ≤ w ^ 2` for monotone functions of
independent bits. The roof lies above the star since one can replace the center of the star by a
triangle of edges with probability `1 - η`, and above the triangle since one can add a star with
arms of probability `η`. In the second case the edges of the triangle have to be changed such that
the law stays over `P`; the intermediate value theorem for the height gives the new edges.

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on the body of road
laws.
-/

@[expose] public section

open Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation

variable {P : Fin 3 → ℝ} {μ : Setoid (Fin 3) → ℝ} {w : ℝ}

/-- **The floor**: the least probability that three terminals are joined, among the laws of the body
with the connection probabilities `P`. -/
noncomputable def bodyFloor (P : Fin 3 → ℝ) : ℝ := sInf {w | lawOver P w ∈ bondClosure (Fin 3)}

/-- **The roof**: the largest probability that three terminals are joined, among the laws of the
body with the connection probabilities `P`. -/
noncomputable def bodyRoof (P : Fin 3 → ℝ) : ℝ := sSup {w | lawOver P w ∈ bondClosure (Fin 3)}

/-! ### The body between floor and roof -/

/-- The star over a point of the base is a law of the body. -/
theorem lawOver_starHeight_mem_bondClosure (hP : P ∈ bodyBase) :
    lawOver P (starHeight P) ∈ bondClosure (Fin 3) := by
  by_cases h : P ∈ openBodyBase
  · exact bondLaws_subset_bondClosure _ (lawOver_starHeight_mem_bondLaws h)
  · exact (lawOver_mem_bondClosure_iff_of_notMem hP h).2 rfl

private theorem isCompact_setOf_lawOver (P : Fin 3 → ℝ) :
    IsCompact {w | lawOver P w ∈ bondClosure (Fin 3)} := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := P 0)).of_isClosed_subset ?_ fun w hw => ?_
  · exact (isClosed_bondClosure _).preimage (continuous_lawOver.comp (by fun_prop :
      Continuous fun w : ℝ => (P, w)))
  · have h1 := nonneg_of_mem_bondClosure hw ⊤
    have h2 := nonneg_of_mem_bondClosure hw (alone 0)
    rw [lawOver_top] at h1
    rw [lawOver_alone] at h2
    exact ⟨h1, by linarith⟩

/-- Over a point of the base the floor is the least height of a law of the body. -/
theorem isLeast_bodyFloor (hP : P ∈ bodyBase) :
    IsLeast {w | lawOver P w ∈ bondClosure (Fin 3)} (bodyFloor P) :=
  (isCompact_setOf_lawOver P).isLeast_sInf ⟨_, lawOver_starHeight_mem_bondClosure hP⟩

/-- Over a point of the base the roof is the largest height of a law of the body. -/
theorem isGreatest_bodyRoof (hP : P ∈ bodyBase) :
    IsGreatest {w | lawOver P w ∈ bondClosure (Fin 3)} (bodyRoof P) :=
  (isCompact_setOf_lawOver P).isGreatest_sSup ⟨_, lawOver_starHeight_mem_bondClosure hP⟩

/-- Outside the open base the floor is the height of the star. -/
theorem bodyFloor_eq_starHeight (hP : P ∈ bodyBase) (h : P ∉ openBodyBase) :
    bodyFloor P = starHeight P :=
  (lawOver_mem_bondClosure_iff_of_notMem hP h).1 (isLeast_bodyFloor hP).1

/-- Outside the open base the roof is the height of the star. -/
theorem bodyRoof_eq_starHeight (hP : P ∈ bodyBase) (h : P ∉ openBodyBase) :
    bodyRoof P = starHeight P :=
  (lawOver_mem_bondClosure_iff_of_notMem hP h).1 (isGreatest_bodyRoof hP).1

/-- **Over a point of the base the laws of the body are those between floor and roof.** -/
theorem lawOver_mem_bondClosure_iff (hP : P ∈ bodyBase) :
    lawOver P w ∈ bondClosure (Fin 3) ↔ w ∈ Set.Icc (bodyFloor P) (bodyRoof P) := by
  refine ⟨fun h => ⟨(isLeast_bodyFloor hP).2 h, (isGreatest_bodyRoof hP).2 h⟩, fun h => ?_⟩
  by_cases hP' : P ∈ openBodyBase
  · exact (ordConnected_setOf_lawOver_mem_bondClosure hP').out (isLeast_bodyFloor hP).1
      (isGreatest_bodyRoof hP).1 h
  · rw [bodyFloor_eq_starHeight hP hP', bodyRoof_eq_starHeight hP hP', Set.Icc_self] at h
    exact (lawOver_mem_bondClosure_iff_of_notMem hP hP').2 h

/-- **The body between floor and roof.** -/
theorem mem_bondClosure_iff : μ ∈ bondClosure (Fin 3) ↔ ∑ π, μ π = 1 ∧ pairProb μ ∈ bodyBase ∧
    μ ⊤ ∈ Set.Icc (bodyFloor (pairProb μ)) (bodyRoof (pairProb μ)) := by
  constructor
  · intro h
    have h1 := sum_eq_one_of_mem_bondClosure h
    have h2 := pairProb_mem_bodyBase h
    exact ⟨h1, h2, (lawOver_mem_bondClosure_iff h2).1 (by rwa [lawOver_pairProb h1])⟩
  · rintro ⟨h1, h2, h3⟩
    rw [← lawOver_pairProb h1]
    exact (lawOver_mem_bondClosure_iff h2).2 h3

/-- The body is the set of the laws `lawOver P w` with `P` in the base and `w` between floor and
roof. -/
theorem bondClosure_eq_setOf_floor_roof : bondClosure (Fin 3) =
    {μ | ∃ P ∈ bodyBase, ∃ w ∈ Set.Icc (bodyFloor P) (bodyRoof P), μ = lawOver P w} := by
  ext μ
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := mem_bondClosure_iff.1 h
    exact ⟨_, h2, _, h3, (lawOver_pairProb h1).symm⟩
  · rintro ⟨P, hP, w, hw, rfl⟩
    exact (lawOver_mem_bondClosure_iff hP).2 hw

/-! ### Continuity -/

/-- If no law of the body over `P` lies in the closed set `Z`, then the same holds over all points
near `P`. -/
private theorem eventually_forall_notMem {Z : Set (Setoid (Fin 3) → ℝ)} (hZ : IsClosed Z)
    (h : ∀ μ ∈ bondClosure (Fin 3), pairProb μ = P → μ ∉ Z) :
    ∀ᶠ P' in 𝓝 P, ∀ μ ∈ bondClosure (Fin 3), pairProb μ = P' → μ ∉ Z := by
  have hcl : IsClosed (pairProb '' (bondClosure (Fin 3) ∩ Z)) :=
    (((isCompact_bondClosure _).inter_right hZ).image continuous_pairProb).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds (x := P) (by
    rintro ⟨μ, ⟨h1, h2⟩, h3⟩
    exact h μ h1 h3 h2)] with P' hP' μ h1 h2 h3
  exact hP' ⟨μ, ⟨h1, h3⟩, h2⟩

/-- Near a law of the body over a point `P` of the open base there are laws of the body over all
points near `P`. -/
private theorem eventually_exists_mem (hμ : μ ∈ bondClosure (Fin 3))
    (hP : pairProb μ ∈ openBodyBase) {U : Set (Setoid (Fin 3) → ℝ)} (hU : U ∈ 𝓝 μ) :
    ∀ᶠ P' in 𝓝 (pairProb μ), ∃ ν ∈ bondClosure (Fin 3), pairProb ν = P' ∧ ν ∈ U := by
  obtain ⟨r, hr, h⟩ := exists_eventually_hangAll_lawJoin_mem hμ
    ((pairProb_mem_openBodyBase_iff hμ).1 hP) hU
  have hc : Tendsto (fun P' : Fin 3 → ℝ => (μ, P')) (𝓝 (pairProb μ)) (𝓝 (μ, pairProb μ)) :=
    (by fun_prop : Continuous fun P' : Fin 3 → ℝ => (μ, P')).tendsto _
  filter_upwards [hc.eventually h] with P' ⟨τ, hτ, h1, h2⟩
  exact ⟨_, hangAll_mem_bondClosure hτ (lawJoin_triangleLaw_mem_bondClosure hr hμ), h2, h1⟩

/-- **The roof is continuous.** -/
theorem continuousOn_bodyRoof : ContinuousOn bodyRoof bodyBase := by
  intro P hP
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · by_cases hP' : P ∈ openBodyBase
    · have h := eventually_exists_mem (isGreatest_bodyRoof hP).1 (by rwa [pairProb_lawOver])
        (U := {ν | c < ν ⊤}) ((isOpen_lt continuous_const (continuous_apply ⊤)).mem_nhds (by
          simpa using hc))
      rw [pairProb_lawOver] at h
      filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with P' ⟨ν, h1, h2, h3⟩ h4
      exact lt_of_lt_of_le h3 (h2 ▸ (mem_bondClosure_iff.1 h1).2.2.2)
    · -- over the boundary all laws near `P` are close to the only law over `P`
      have h := eventually_forall_notMem (P := P) (Z := {ν | ν ⊤ ≤ c})
        (isClosed_le (continuous_apply ⊤) continuous_const) fun ν h1 h2 h3 => by
          have h4 := top_eq_starHeight_of_notMem h1 (by rwa [h2])
          rw [h2, ← bodyRoof_eq_starHeight hP hP'] at h4
          exact (h4 ▸ hc).not_ge h3
      filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with P' h1 h2
      simpa using h1 _ (isGreatest_bodyRoof h2).1 (pairProb_lawOver _ _)
  · have h := eventually_forall_notMem (P := P) (Z := {ν | c ≤ ν ⊤})
      (isClosed_le continuous_const (continuous_apply ⊤)) fun ν h1 h2 h3 =>
        (h3.trans (h2 ▸ (mem_bondClosure_iff.1 h1).2.2.2)).not_gt hc
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with P' h1 h2
    simpa using h1 _ (isGreatest_bodyRoof h2).1 (pairProb_lawOver _ _)

/-- **The floor is continuous.** -/
theorem continuousOn_bodyFloor : ContinuousOn bodyFloor bodyBase := by
  intro P hP
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have h := eventually_forall_notMem (P := P) (Z := {ν | ν ⊤ ≤ c})
      (isClosed_le (continuous_apply ⊤) continuous_const) fun ν h1 h2 h3 =>
        (h3.trans_lt hc).not_ge (h2 ▸ (mem_bondClosure_iff.1 h1).2.2.1)
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with P' h1 h2
    simpa using h1 _ (isLeast_bodyFloor h2).1 (pairProb_lawOver _ _)
  · by_cases hP' : P ∈ openBodyBase
    · have h := eventually_exists_mem (isLeast_bodyFloor hP).1 (by rwa [pairProb_lawOver])
        (U := {ν | ν ⊤ < c}) ((isOpen_lt (continuous_apply ⊤) continuous_const).mem_nhds (by
          simpa using hc))
      rw [pairProb_lawOver] at h
      filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with P' ⟨ν, h1, h2, h3⟩ h4
      exact lt_of_le_of_lt (h2 ▸ (mem_bondClosure_iff.1 h1).2.2.1) h3
    · have h := eventually_forall_notMem (P := P) (Z := {ν | c ≤ ν ⊤})
        (isClosed_le continuous_const (continuous_apply ⊤)) fun ν h1 h2 h3 => by
          have h4 := top_eq_starHeight_of_notMem h1 (by rwa [h2])
          rw [h2, ← bodyFloor_eq_starHeight hP hP'] at h4
          exact (h4 ▸ hc).not_ge h3
      filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with P' h1 h2
      simpa using h1 _ (isLeast_bodyFloor h2).1 (pairProb_lawOver _ _)

/-! ### The floor -/

/-- **Not below the star and the triangle.** A law in `cubicRegion`, that is, a law of three
terminals in a network with hyperedges, that lies over a point `P` of the open base is at least as
high as the star or as the triangle over `P`. -/
theorem min_le_of_lawOver_mem_cubicRegion (hP : P ∈ openBodyBase)
    (h : lawOver P w ∈ cubicRegion) : min (starHeight P) (triangleHeight P) ≤ w := by
  have hnn := (mem_cubicRegion_iff.1 h).1
  refine min_le_iff.2 ?_
  rcases isolProb_prod_le_or_connProb_prod_le h with h | h
  · right
    rw [← Fin.prod_univ_three (isolProb (lawOver P w))] at h
    exact not_lt.1 fun hlt =>
      ((sq_bot_lt_prod_isolProb_iff hP (lawOver_nonneg_iff.1 hnn)).2 hlt).not_ge h
  · left
    have h0 := hnn ⊤
    rw [lawOver_top] at h0
    refine Real.sqrt_le_iff.2 ⟨h0, ?_⟩
    simpa [prod_connProb_eq] using h

/-- **The floor over the open base** is the smaller of the heights of the star and of the
triangle. -/
theorem bodyFloor_eq_min (hP : P ∈ openBodyBase) :
    bodyFloor P = min (starHeight P) (triangleHeight P) := by
  have hleast := isLeast_bodyFloor (openBodyBase_subset_bodyBase hP)
  have hle : ∀ {w}, lawOver P w ∈ bondLaws (Fin 3) → bodyFloor P ≤ w := fun h =>
    hleast.2 (bondLaws_subset_bondClosure _ h)
  exact le_antisymm (le_min (hle (lawOver_starHeight_mem_bondLaws hP))
    (hle (lawOver_triangleHeight_mem_bondLaws hP)))
      (min_le_of_lawOver_mem_cubicRegion hP (bondClosure_subset_cubicRegion hleast.1))

/-! ### Finite networks below the roof -/

/-- Near a law of the body over a point `P` of the open base there are laws of finite networks over
the same point. -/
private theorem exists_mem_bondLaws_near (hμ : μ ∈ bondClosure (Fin 3))
    (hP : pairProb μ ∈ openBodyBase) {U : Set (Setoid (Fin 3) → ℝ)} (hU : U ∈ 𝓝 μ) :
    ∃ ν ∈ bondLaws (Fin 3), pairProb ν = pairProb μ ∧ ν ∈ U := by
  obtain ⟨r, hr, h⟩ := exists_eventually_hangAll_lawJoin_mem hμ
    ((pairProb_mem_openBodyBase_iff hμ).1 hP) hU
  have hc : Tendsto (fun ν : Setoid (Fin 3) → ℝ => (ν, pairProb μ)) (𝓝 μ) (𝓝 (μ, pairProb μ)) :=
    (by fun_prop : Continuous fun ν : Setoid (Fin 3) → ℝ => (ν, pairProb μ)).tendsto _
  obtain ⟨ν, hν, τ, hτ, h1, h2⟩ :=
    ((mem_closure_iff_frequently.1 hμ).and_eventually (hc.eventually h)).exists
  exact ⟨_, hangAll_mem_bondLaws hτ (lawJoin_triangleLaw_mem_bondLaws hr hν), h2, h1⟩

/-- **Below the roof there are only laws of finite networks.** Over a point `P` of the open base
every height from the floor up to the roof, except perhaps the roof itself, is the height of the law
of a bond network. -/
theorem lawOver_mem_bondLaws_of_lt_bodyRoof (hP : P ∈ openBodyBase) (h1 : bodyFloor P ≤ w)
    (h2 : w < bodyRoof P) : lawOver P w ∈ bondLaws (Fin 3) := by
  have hP' := openBodyBase_subset_bodyBase hP
  -- the floor is attained by a finite network
  have hfloor : lawOver P (bodyFloor P) ∈ bondLaws (Fin 3) := by
    rw [bodyFloor_eq_min hP]
    rcases min_choice (starHeight P) (triangleHeight P) with h | h <;> rw [h]
    exacts [lawOver_starHeight_mem_bondLaws hP, lawOver_triangleHeight_mem_bondLaws hP]
  -- and some finite network lies above `w`
  obtain ⟨ν, hν, h3, h4⟩ := exists_mem_bondLaws_near (isGreatest_bodyRoof hP').1
    (by rwa [pairProb_lawOver]) (U := {ν | w < ν ⊤})
    ((isOpen_lt continuous_const (continuous_apply ⊤)).mem_nhds (by simpa using h2))
  rw [pairProb_lawOver] at h3
  have h5 : lawOver P (ν ⊤) ∈ bondLaws (Fin 3) := by
    rwa [← h3, lawOver_pairProb (sum_eq_one_of_mem_bondClosure (bondLaws_subset_bondClosure _ hν))]
  exact (ordConnected_setOf_lawOver_mem_bondLaws hP).out hfloor h5 ⟨h1, le_of_lt h4⟩

/-! ### The roof -/

/-- **The roof lies below the smallest connection probability.** -/
theorem bodyRoof_lt_pairProb (hP : P ∈ openBodyBase) (i : Fin 3) : bodyRoof P < P i := by
  have hμ := (isGreatest_bodyRoof (openBodyBase_subset_bodyBase hP)).1
  have h := (pairProb_mem_openBodyBase_iff hμ).1 (by rwa [pairProb_lawOver]) (alone i)
  rw [lawOver_alone] at h
  linarith

/-- The inequality behind the two constructions: `(1 - 2 η² + η³)³ < (1 - 3 η² + 2 η³)²` for small
`η > 0`. The two bases are the connection probability and the height of a triangle with edges of
probability `1 - η`. -/
private theorem cube_lt_sq {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) :
    (1 - 2 * η ^ 2 + η ^ 3) ^ 3 < (1 - 3 * η ^ 2 + 2 * η ^ 3) ^ 2 := by
  have h : (1 - 3 * η ^ 2 + 2 * η ^ 3) ^ 2 - (1 - 2 * η ^ 2 + η ^ 3) ^ 3 =
      η ^ 3 * ((1 - 3 * η) + η ^ 3 * (9 - 12 * η) + η ^ 5 * (6 - η)) := by ring
  have h2 : 0 < η ^ 3 * ((1 - 3 * η) + η ^ 3 * (9 - 12 * η) + η ^ 5 * (6 - η)) :=
    mul_pos (by positivity) (add_pos (add_pos (by linarith)
      (mul_pos (by positivity) (by linarith))) (mul_pos (by positivity) (by linarith)))
  linarith

/-- **The roof lies above the star.** Replace the center of the star over `P` by a triangle of edges
with probability `1 - η`. -/
theorem starHeight_lt_bodyRoof (hP : P ∈ openBodyBase) : starHeight P < bodyRoof P := by
  have hP0 : ∀ i, 0 < P i := fun i => (hP i).1.1
  -- the triangle
  have hpair : ∀ η i, pairProb (triangleLaw fun _ => 1 - η) i = 1 - 2 * η ^ 2 + η ^ 3 :=
    fun η i => by
      rw [pairProb_eq_isolProb (sum_triangleLaw _), isolProb_triangleLaw, isolProb_triangleLaw,
        triangleLaw_bot, prod_const, card_univ, Fintype.card_fin]
      ring
  have htop : ∀ η, triangleLaw (fun _ => 1 - η) ⊤ = 1 - 3 * η ^ 2 + 2 * η ^ 3 := fun η => by
    have h := lawOver_pairProb (sum_triangleLaw fun _ => 1 - η)
    have h1 := congrFun h ⊥
    rw [lawOver_bot, sum_congr rfl fun i _ => hpair η i, triangleLaw_bot] at h1
    simp only [sum_const, prod_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  have hfun : ∀ η, pairProb (triangleLaw fun _ => 1 - η) = fun _ => 1 - 2 * η ^ 2 + η ^ 3 :=
    fun η => funext (hpair η)
  -- for small `η` its star coordinates are larger than those of `P`
  have harm : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i,
      starArm P i < starArm (pairProb (triangleLaw fun _ => 1 - η)) i := by
    refine nhdsWithin_le_nhds (eventually_all.2 fun i => ?_)
    have hc : ContinuousAt (fun η : ℝ => starArm (fun _ => 1 - 2 * η ^ 2 + η ^ 3) i) 0 :=
      ContinuousAt.comp (g := fun P => starArm P i) (continuousAt_starArm (by norm_num))
        (by fun_prop)
    simp only [hfun]
    have h1 : starArm (fun _ => 1 - 2 * (0 : ℝ) ^ 2 + 0 ^ 3) i = 1 := by
      simp [starArm, starHeight]
    exact hc.eventually_const_lt
      (((mem_openBodyBase_iff_starArm hP0).1 hP i).trans_eq h1.symm)
  obtain ⟨η, h1, h2, h3⟩ := (harm.and ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := h3
  have hp : 0 < 1 - 2 * η ^ 2 + η ^ 3 := by nlinarith [pow_pos hη 3]
  have hw : 0 < 1 - 3 * η ^ 2 + 2 * η ^ 3 := by nlinarith [pow_pos hη 3]
  have hT0 : ∀ i, 0 < pairProb (triangleLaw fun _ => 1 - η) i := fun i => by rwa [hpair]
  -- hang its terminals on pendant edges
  have hmem : lawOver P (starHeight P * (triangleLaw (fun _ => 1 - η) ⊤ /
      starHeight (pairProb (triangleLaw fun _ => 1 - η)))) ∈ bondClosure (Fin 3) := by
    rw [← hangAll_starArm_div (sum_triangleLaw _) hT0 hP0]
    refine hangAll_mem_bondClosure (fun i => ⟨(div_pos (starArm_pos hP0 i) (starArm_pos hT0 i)).le,
      div_le_one_of_le₀ (h1 i).le (starArm_pos hT0 i).le⟩) (bondLaws_subset_bondClosure _
        (boundedBondLaws_subset_bondLaws _ _ (triangleLaw_mem_boundedBondLaws fun _ =>
          ⟨by linarith, by linarith⟩)))
  refine lt_of_lt_of_le ?_ ((isGreatest_bodyRoof (openBodyBase_subset_bodyBase hP)).2 hmem)
  refine lt_mul_of_one_lt_right (starHeight_pos hP0) ((one_lt_div (starHeight_pos hT0)).2 ?_)
  rw [htop, starHeight, Real.sqrt_lt' hw, prod_congr rfl fun i _ => hpair η i, prod_const,
    card_univ, Fintype.card_fin]
  exact cube_lt_sq hη h2

/-- **The roof lies above the triangle.** Add a star with three arms of probability `η` to a
triangle whose edges are a little weaker than in the triangle over `P`. -/
theorem triangleHeight_lt_bodyRoof (hP : P ∈ openBodyBase) : triangleHeight P < bodyRoof P := by
  obtain ⟨hT1, hT2⟩ := triangleHeight_mem_Ioo hP
  obtain ⟨u, hu1, hu2⟩ := exists_between hT2
  have huP : ∀ i, u < P i := fun i => (lt_inf'_iff _).1 hu2 i (mem_univ i)
  have hbot : Continuous fun w => lawOver P w ⊥ := by
    simp only [lawOver_bot]
    fun_prop
  have hisol : Continuous fun w => ∏ i, isolProb (lawOver P w) i := by
    simp only [isolProb_lawOver]
    fun_prop
  have hpos : ∀ w ∈ Set.Icc (triangleHeight P) u, ∀ π, 0 < lawOver P w π := fun w hw =>
    lawOver_pos_iff.2 ⟨hT1.trans_le hw.1, hw.2.trans_lt hu2⟩
  -- write `a` for the mass at `⊥` and `b` for the isolation probabilities of the weak star
  have ha : Continuous fun η : ℝ => 1 - 3 * η ^ 2 + 2 * η ^ 3 := by fun_prop
  have hb : Continuous fun η : ℝ => 1 - 2 * η ^ 2 + η ^ 3 := by fun_prop
  have hev1 : ∀ᶠ η : ℝ in 𝓝 0, (1 - 3 * η ^ 2 + 2 * η ^ 3) ^ 2 *
      ∏ i, isolProb (lawOver P u) i < (1 - 2 * η ^ 2 + η ^ 3) ^ 3 * lawOver P u ⊥ ^ 2 := by
    refine (((ha.pow 2).mul continuous_const).continuousAt).eventually_lt
      (((hb.pow 3).mul continuous_const).continuousAt) ?_
    simpa using (prod_isolProb_lt_sq_bot_iff hP ⟨(hT1.trans hu1).le, hu2.le⟩).2 hu1
  have hev2 : ∀ᶠ η : ℝ in 𝓝 0, ∀ i, (1 - 2 * η ^ 2 + η ^ 3) - (1 - 3 * η ^ 2 + 2 * η ^ 3) <
      (1 - 3 * η ^ 2 + 2 * η ^ 3) * (P i - u) := eventually_all.2 fun i => by
    refine ((hb.sub ha).continuousAt).eventually_lt ((ha.mul continuous_const).continuousAt) ?_
    simpa using huP i
  obtain ⟨η, ⟨h1, h2, h3⟩, h4⟩ := (((eventually_nhdsWithin_of_eventually_nhds hev1).and
    ((eventually_nhdsWithin_of_eventually_nhds hev2).and (eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))))).and
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hη : 0 < η := h4
  have hlt := cube_lt_sq hη h3
  have hs1 : starLaw (fun _ : Fin 3 => η) ⊥ = 1 - 3 * η ^ 2 + 2 * η ^ 3 := by
    rw [starLaw_const, lawOver_bot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hs2 : ∀ i, isolProb (starLaw fun _ : Fin 3 => η) i = 1 - 2 * η ^ 2 + η ^ 3 := fun i => by
    rw [starLaw_const, isolProb_lawOver, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hstar : starLaw (fun _ : Fin 3 => η) ∈ boundedBondLaws (Fin 3) 1 3 :=
    starLaw_mem_boundedBondLaws fun _ => ⟨hη.le, by linarith⟩
  set a := 1 - 3 * η ^ 2 + 2 * η ^ 3 with ha'
  set b := 1 - 2 * η ^ 2 + η ^ 3 with hb'
  have hb0 : 0 < b := by nlinarith [pow_pos hη 3]
  have ha0 : 0 < a := by nlinarith [pow_pos hη 3]
  -- the height at which the law over `P` is a triangle joined with the weak star
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Ioo hu1.le
    (f := fun w => b ^ 3 * lawOver P w ⊥ ^ 2 - a ^ 2 * ∏ i, isolProb (lawOver P w) i)
    ((continuous_const.mul (hbot.pow 2)).sub (continuous_const.mul hisol)).continuousOn
    (show (0 : ℝ) ∈ _ from ⟨by
      have h5 := (sq_bot_eq_prod_isolProb_iff hP ⟨hT1.le, hT2.le⟩).2 rfl
      have h6 := hpos _ ⟨le_rfl, hu1.le⟩ ⊥
      simp only [← h5]
      nlinarith [pow_pos h6 2], sub_pos.2 h1⟩)
  have hmass := hpos w (Set.Ioo_subset_Icc_self hw)
  refine hw.1.trans_le ((isGreatest_bodyRoof (openBodyBase_subset_bodyBase hP)).2 ?_)
  set o := lawOver P w ⊥ with ho
  have hoI : ∀ i, isolProb (lawOver P w) i = o + (P i - w) := fun i => by
    rw [isolProb_fin_three, lawOver_alone]
  have hI0 : ∀ i, 0 < isolProb (lawOver P w) i := fun i => by
    rw [isolProb_fin_three]
    exact add_pos (hmass _) (hmass _)
  have ho1 : o ≤ 1 := by
    have h5 := sum_lawOver P w
    rw [sum_setoid_fin_three, Fin.sum_univ_three] at h5
    linarith [hmass ⊤, hmass (alone 0), hmass (alone 1), hmass (alone 2)]
  have hba : 0 < b - a := by
    have h5 : b - a = η ^ 2 * (1 - η) := by
      rw [ha', hb']
      ring
    rw [h5]
    exact mul_pos (by positivity) (by linarith)
  have hsmall : ∀ i, o * b < a * isolProb (lawOver P w) i := fun i => by
    have h5 := h2 i
    have h6 : a * (P i - u) ≤ a * (P i - w) := by gcongr; exact hw.2.le
    have h7 : o * (b - a) ≤ b - a := mul_le_of_le_one_left hba.le ho1
    rw [hoI]
    linarith
  have hrel : b ^ 3 * o ^ 2 = a ^ 2 * ∏ i, isolProb (lawOver P w) i := sub_eq_zero.1 hw0
  have heq : lawOver P w = lawJoin
      (triangleLaw fun i => 1 - o * b / (a * isolProb (lawOver P w) i))
      (starLaw fun _ : Fin 3 => η) := by
    refine eq_of_isolProb ?_ ?_ fun i => ?_
    · rw [sum_lawJoin, sum_triangleLaw, sum_starLaw, sum_lawOver, mul_one]
    · rw [lawJoin_apply_bot, triangleLaw_bot, hs1, ← ho]
      simp only [sub_sub_cancel, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
        prod_mul_distrib]
      have h5 := (prod_pos fun i (_ : i ∈ univ) => hI0 i).ne'
      field_simp
      linear_combination (-o) * hrel
    · rw [isolProb_lawJoin, isolProb_triangleLaw, hs2]
      rw [Fin.prod_univ_three_rotate _ i] at hrel
      have h5 := (hI0 i).ne'
      have h6 := (hI0 (i + 1)).ne'
      have h7 := (hI0 (i + 2)).ne'
      simp only [sub_sub_cancel]
      field_simp
      linear_combination -hrel
  rw [Set.mem_ofPred_eq, heq]
  refine lawJoin_mem_bondClosure (bondLaws_subset_bondClosure _ (boundedBondLaws_subset_bondLaws _ _
    (triangleLaw_mem_boundedBondLaws fun i => ⟨?_, ?_⟩))) (bondLaws_subset_bondClosure _
      (boundedBondLaws_subset_bondLaws _ _ hstar))
  · exact sub_nonneg.2 (div_le_one_of_le₀ (hsmall i).le (mul_pos ha0 (hI0 i)).le)
  · exact sub_le_self _ (div_pos (mul_pos (hmass ⊥) hb0) (mul_pos ha0 (hI0 i))).le

/-! ### The theorem -/

/-- **Floor and roof.** There are continuous functions `f ≤ g` on the base such that the body
consists of the laws over `P` with the heights in `[f P, g P]`, for `P` in the base.

* Outside the open base both are the height `√(P 0 * P 1 * P 2)` of the star. Over the open base `f`
  is the smaller of the heights of the star and of the triangle with the connection probabilities
  `P`, while `g` is larger than both and smaller than each `P i`.
* Over the open base every law of the body whose height is smaller than `g P` is the law of a finite
  network. -/
theorem floor_and_roof : ∃ f g : (Fin 3 → ℝ) → ℝ,
    ContinuousOn f bodyBase ∧ ContinuousOn g bodyBase ∧
    bondClosure (Fin 3) = {μ | ∃ P ∈ bodyBase, ∃ w ∈ Set.Icc (f P) (g P), μ = lawOver P w} ∧
    (∀ P ∈ bodyBase \ openBodyBase, f P = starHeight P ∧ g P = starHeight P) ∧
    (∀ P ∈ openBodyBase, f P = min (starHeight P) (triangleHeight P) ∧
      max (starHeight P) (triangleHeight P) < g P ∧ ∀ i, g P < P i) ∧
    ∀ P ∈ openBodyBase, ∀ w ∈ Set.Ico (f P) (g P), lawOver P w ∈ bondLaws (Fin 3) :=
  ⟨bodyFloor, bodyRoof, continuousOn_bodyFloor, continuousOn_bodyRoof,
    bondClosure_eq_setOf_floor_roof,
    fun _ hP => ⟨bodyFloor_eq_starHeight hP.1 hP.2, bodyRoof_eq_starHeight hP.1 hP.2⟩,
    fun _ hP => ⟨bodyFloor_eq_min hP,
      max_lt (starHeight_lt_bodyRoof hP) (triangleHeight_lt_bodyRoof hP), bodyRoof_lt_pairProb hP⟩,
    fun _ hP _ hw => lawOver_mem_bondLaws_of_lt_bodyRoof hP hw.1 hw.2⟩

/-! ### Three equal connection probabilities -/

/-- Three equal connection probabilities in `(0, 1)` form a point of the open base. -/
theorem const_mem_openBodyBase {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (fun _ => p) ∈ openBodyBase := fun _ =>
  ⟨hp, mul_lt_of_lt_one_right hp.1 hp.2⟩

/-- The star with three equal connection probabilities `p` has the height `p ^ (3 / 2)`. -/
theorem starHeight_const {p : ℝ} (hp : 0 ≤ p) : starHeight (fun _ => p) = p ^ (3 / 2 : ℝ) := by
  rw [starHeight, prod_const, card_univ, Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hp]
  norm_num

/-- **One interval.** Let `0 < p < 1`. The probabilities `w` that all three terminals are joined,
for the laws of the body in which every two terminals are joined with probability `p`, form a closed
interval that contains `p ^ (3 / 2)`. -/
theorem setOf_lawOver_const_mem_bondClosure {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    {w | lawOver (fun _ => p) w ∈ bondClosure (Fin 3)} =
        Set.Icc (bodyFloor fun _ => p) (bodyRoof fun _ => p) ∧
      p ^ (3 / 2 : ℝ) ∈ Set.Icc (bodyFloor fun _ => p) (bodyRoof fun _ => p) := by
  have hP := openBodyBase_subset_bodyBase (const_mem_openBodyBase hp)
  refine ⟨Set.ext fun w => lawOver_mem_bondClosure_iff hP, ?_⟩
  rw [← starHeight_const hp.1.le]
  exact (lawOver_mem_bondClosure_iff hP).1 (lawOver_starHeight_mem_bondClosure hP)

end Percolation
