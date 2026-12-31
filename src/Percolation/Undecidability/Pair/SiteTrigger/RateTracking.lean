/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.AbortBound

/-!
# Tracking the rates of individual ports

Exhaustion of a mark cluster closes its guard unless the exploration aborts. We track the
product of the guard deficit and the miss probability, separating the drifts caused by large
queries at this mark and at other marks. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteTrigger

variable {V E : Type*} [Fintype V]

/-- Adding open edges whose member sets are disjoint from `G.cluster ω₁ A` does not enlarge the
cluster of `A`. -/
private theorem cluster_eq_of_disjoint_diff (G : Network V E) {ω₁ ω₂ : E → Bool} (hle : ω₁ ≤ ω₂)
    (A : Finset V)
    (hdisj : ∀ e : E, ω₁ e = false → ω₂ e = true → Disjoint (G.members e) (G.cluster ω₁ A)) :
    G.cluster ω₂ A = G.cluster ω₁ A := by
  refine Subset.antisymm (G.cluster_subset (G.subset_cluster _ _) ?_) (G.cluster_mono hle A)
  intro e he hhit
  exact G.members_subset_cluster (Bool.eq_true_of_not_eq_false fun h => hhit (hdisj e h he)) hhit

variable {m : ℕ} {T : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
variable (pt : PortTriple m T) (G : Network V E) (f : T → V) (p : E → ℝ) (τ : ℝ)

/-- All ports `j < phase` have exhausted their candidate edges touching `B_j`'s known open cluster.
-/
def ClosedBelow (S : Finset E) (v : E → Bool) (phase : ℕ) : Prop :=
  ∀ j : Fin m, j.val < phase → candEdges pt G f S v j = ∅

/-- Querying any fresh edge `e ∉ S` preserves `ClosedBelow` for all completed phases `j < phase`. -/
theorem closedBelow_insert {S : Finset E} {v : E → Bool} {phase : ℕ}
    (hcb : ClosedBelow pt G f S v phase) {e : E} (he : e ∉ S) (b : Bool) :
    ClosedBelow pt G f (insert e S) (Function.update v e b) phase := by
  classical
  intro j hj
  have hprev := hcb j hj
  have hdisj_all : ∀ e' : E, e' ∉ S →
      Disjoint (G.members e') (G.cluster (knownOpen S v) {f (pt.B j)}) := by
    intro e' he'
    by_contra hnd
    have hmem : e' ∈ candEdges pt G f S v j := by
      unfold candEdges
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ e', he'⟩, hnd⟩
    rw [hprev] at hmem; exact notMem_empty _ hmem
  have hle : knownOpen S v ≤ knownOpen (insert e S) (Function.update v e b) := by
    intro x
    unfold knownOpen
    by_cases hx : x ∈ S ∧ v x = true
    · have hxe : x ≠ e := fun hEq => he (hEq ▸ hx.1)
      rw [decide_eq_true hx, decide_eq_true ⟨mem_insert_of_mem hx.1, by simp [hxe, hx.2]⟩]
    · rw [decide_eq_false hx]; exact Bool.false_le _
  have hcl : G.cluster (knownOpen (insert e S) (Function.update v e b)) {f (pt.B j)} =
      G.cluster (knownOpen S v) {f (pt.B j)} := by
    refine cluster_eq_of_disjoint_diff G hle _ fun e' h1 h2 => ?_
    have he'_eq : e' = e := by
      by_contra hne
      unfold knownOpen at h1 h2
      have h2' : e' ∈ insert e S ∧ Function.update v e b e' = true := of_decide_eq_true h2
      have h1' : ¬(e' ∈ S ∧ v e' = true) := of_decide_eq_false h1
      exact h1' ⟨(mem_insert.1 h2'.1).resolve_left hne, by
        simpa [Function.update_of_ne hne] using h2'.2⟩
    subst he'_eq
    exact hdisj_all e' he
  rw [eq_empty_iff_forall_notMem]
  intro e' he'
  have hneS : e' ∉ insert e S := notMem_of_mem_candEdges pt G f he'
  have hnd := not_disjoint_of_mem_candEdges pt G f he'
  rw [hcl] at hnd
  exact hnd (hdisj_all e' fun h => hneS (mem_insert_of_mem h))

/-- When `ClosedBelow S v m` and `¬Aborted`, every port's conditional guard mean `guardMean i`
vanishes identically. -/
private theorem guardMean_eq_zero_of_closedBelow {hp : IsBias p} {S : Finset E} {v : E → Bool}
    {largeSum : ℝ} (hcb : ClosedBelow pt G f S v m)
    (hnab : ¬Aborted pt G f p τ S v largeSum) (i : Fin m) :
    guardMean pt G f p S v i = 0 := by
  classical
  have hdisj_all : ∀ e' : E, e' ∉ S →
      Disjoint (G.members e') (G.cluster (knownOpen S v) {f (pt.B i)}) := by
    intro e' he'
    by_contra hnd
    have hmem : e' ∈ candEdges pt G f S v i := by
      unfold candEdges
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨mem_univ e', he'⟩, hnd⟩
    rw [hcb i i.isLt] at hmem; exact notMem_empty _ hmem
  have hcl_eq : ∀ ω : E → Bool, bernWeight (condBias p S v) ω ≠ 0 →
      G.cluster ω {f (pt.B i)} = G.cluster (knownOpen S v) {f (pt.B i)} := fun ω hw => by
    have hle : knownOpen S v ≤ ω := by
      intro x
      unfold knownOpen
      by_cases hx : x ∈ S ∧ v x = true
      · rw [decide_eq_true hx]
        by_contra h
        have hxf : ω x = false := by cases hω : ω x <;> simp_all
        have hz : bernWeight (condBias p S v) ω = 0 := by
          rw [bernWeight]; refine prod_eq_zero (mem_univ x) ?_; simp [hxf, condBias, hx.1, hx.2]
        exact hw hz
      · rw [decide_eq_false hx]; exact Bool.false_le _
    refine cluster_eq_of_disjoint_diff G hle _ fun e' h1 h2 => ?_
    apply hdisj_all e'
    intro he'S
    have hvf : v e' = false := by
      unfold knownOpen at h1
      have h1' : ¬(e' ∈ S ∧ v e' = true) := of_decide_eq_false h1
      cases hv : v e'
      · rfl
      · exact absurd ⟨he'S, hv⟩ h1'
    have hz : bernWeight (condBias p S v) ω = 0 := by
      rw [bernWeight]; refine prod_eq_zero (mem_univ e') ?_; simp [h2, condBias, he'S, hvf]
    exact hw hz
  -- If `A_i ∈ cluster (knownOpen S v) {B_i}`, then `guardMean i = 1 > 1/4`, contradicting `hnab`.
  have hnotA : f (pt.A i) ∉ G.cluster (knownOpen S v) {f (pt.B i)} := by
    intro hA
    have hm1 : guardMean pt G f p S v i = 1 := by
      rw [guardMean, condOn_eq_bernExp_condBias, ← bernExp_const (condBias p S v) 1, bernExp,
        bernExp]
      refine sum_congr rfl fun ω _ => ?_
      by_cases hw : bernWeight (condBias p S v) ω = 0
      · simp [hw]
      · have hA' : f (pt.A i) ∈ G.cluster ω {f (pt.B i)} := by rw [hcl_eq ω hw]; exact hA
        obtain ⟨u, hu, hconn⟩ := G.mem_cluster.1 hA'
        simp only [mem_singleton] at hu; subst hu
        simp [indGuard, indTripleGuard, hconn]
    have hsum_le : ∑ j : Fin m, guardMean pt G f p S v j ≤ 1 / 4 :=
      not_lt.1 fun h => hnab (.inl h)
    have hle1 : guardMean pt G f p S v i ≤ ∑ j : Fin m, guardMean pt G f p S v j :=
      single_le_sum (fun j _ => by
        rw [guardMean, condOn_eq_bernExp_condBias]
        exact bernExp_nonneg (isBias_condBias hp S v) fun ω => (indGuard_mem_Icc pt G f j ω).1)
        (mem_univ i)
    linarith
  rw [guardMean, condOn_eq_bernExp_condBias, ← bernExp_const (condBias p S v) 0, bernExp, bernExp]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hw : bernWeight (condBias p S v) ω = 0
  · simp [hw]
  · have hnc : ¬G.conn ω (f (pt.B i)) (f (pt.A i)) := fun hc =>
      hnotA (by
        rw [← hcl_eq ω hw]
        exact G.mem_cluster.2 ⟨f (pt.B i), mem_singleton_self _, hc⟩)
    simp [indGuard, indTripleGuard, hnc]

/-- Tracked quantity `D_i(S, v, U) = portMissProb p U i * (1 - guardMean i (S, v))`.
-/
noncomputable def trackD (S : Finset E) (v : E → Bool) (U : List (E × Fin m)) (i : Fin m) : ℝ :=
  portMissProb p U i * (1 - guardMean pt G f p S v i)

/-- Accumulated own-port large-query drift `∑_{large (e, i)} 2 τ p e` along suppressed paths. -/
noncomputable def supOwnLargeDrift (i : Fin m) : ExpTree E (Fin m) → ℝ
  | .leaf => 0
  | .ord e lo hi => p e * supOwnLargeDrift i hi + (1 - p e) * supOwnLargeDrift i lo
  | .large e j lo _ => (if j = i then 2 * τ * p e else 0) + supOwnLargeDrift i lo

/-- Accumulated other-port large-query drift `∑_{large (e, j), j ≠ i} p e Δm_i` along suppressed
paths. -/
noncomputable def supOtherLargeDrift (i : Fin m) (S : Finset E) (v : E → Bool) :
    ExpTree E (Fin m) → ℝ
  | .leaf => 0
  | .ord e lo hi =>
      p e * supOtherLargeDrift i (insert e S) (Function.update v e true) hi +
        (1 - p e) * supOtherLargeDrift i (insert e S) (Function.update v e false) lo
  | .large e j lo _ =>
      (if j ≠ i then p e * (guardMean pt G f p (insert e S) (Function.update v e true) i -
          guardMean pt G f p (insert e S) (Function.update v e false) i) else 0) +
        supOtherLargeDrift i (insert e S) (Function.update v e false) lo

/-- Pointwise decomposition of `E_sup |D_i(leaf) - target|` into initial residual, ordinary
martingale `L¹`, own large drift, and other-port large drift. -/
private theorem supExp_abs_trackD_sub_le_aux {hp : IsBias p} {hτ0 : 0 < τ}
    (S S_ord : Finset E) (v : E → Bool) (U : List (E × Fin m)) (phase : ℕ)
    (i : Fin m) (s target : ℝ) :
    let t := exploreTreeAux pt G f p τ S v phase (largeWeightSum p U)
    ExpTree.supExp p (fun S' _ v' U' => |trackD pt G f p S' v' U' i - target|) S S_ord v U t ≤
      |trackD pt G f p S v U i - s - target| +
      supMartingaleAbs p (fun S' v' => guardMean pt G f p S' v' i)
        (fun _ _ U' => -portMissProb p U' i) S v U s t +
      supOwnLargeDrift p τ i t +
      supOtherLargeDrift pt G f p i S v t := by
  classical
  dsimp only
  unfold exploreTreeAux
  by_cases hstop : Aborted pt G f p τ S v (largeWeightSum p U) ∨ m ≤ phase
  · rw [dite_eq_left hstop]
    simp only [ExpTree.supExp, supMartingaleAbs, supOwnLargeDrift, supOtherLargeDrift, add_zero]
    have htri := abs_add_le (trackD pt G f p S v U i - s - target) s
    have heq : trackD pt G f p S v U i - s - target + s = trackD pt G f p S v U i - target := by
      ring
    rw [heq] at htri; exact htri
  · rw [dite_eq_right hstop]; dsimp only
    set i0 : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    by_cases hne : (candEdges pt G f S v i0).Nonempty
    · rw [dite_eq_left hne]
      set e := hne.choose
      have he_not : e ∉ S := notMem_of_mem_candEdges pt G f hne.choose_spec
      have _hdec := card_sub_insert_lt he_not
      by_cases hlarge : 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i0
      · rw [ite_eq_left hlarge]
        simp only [ExpTree.supExp, supMartingaleAbs, supOwnLargeDrift, supOtherLargeDrift]
        have hls_eq : largeWeightSum p U + p e = largeWeightSum p ((e, i0) :: U) := by
          rw [largeWeightSum_cons]; ring
        rw [hls_eq]
        have hrec := supExp_abs_trackD_sub_le_aux (hp := hp) (hτ0 := hτ0)
          (insert e S) S_ord (Function.update v e false) ((e, i0) :: U) phase i s target
        have hq := portMissProb_mem_Icc hp U i
        have hsp := ExpTree.condOn_split_update p he_not (indGuard pt G f i) v
        change guardMean pt G f p S v i =
          p e * guardMean pt G f p (insert e S) (Function.update v e true) i +
            (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) i at hsp
        have hstep_abs :
            |trackD pt G f p (insert e S) (Function.update v e false) ((e, i0) :: U) i -
              trackD pt G f p S v U i| ≤
            (if i0 = i then 2 * τ * p e else 0) +
            (if i0 ≠ i then p e * (guardMean pt G f p (insert e S) (Function.update v e true) i -
              guardMean pt G f p (insert e S) (Function.update v e false) i) else 0) := by
          by_cases heq : i0 = i
          · subst heq
            rw [ite_eq_left rfl, ite_eq_right (not_not.2 rfl), add_zero]
            have hdiff :
                trackD pt G f p (insert e S) (Function.update v e false) ((e, i0) :: U) i0 -
                trackD pt G f p S v U i0 =
                -(portMissProb p U i0 * p e *
                  (1 - guardMean pt G f p (insert e S) (Function.update v e true) i0)) := by
              unfold trackD; rw [portMissProb_cons_eq, hsp]; ring
            rw [hdiff, abs_neg]
            have hm1_le1 : guardMean pt G f p (insert e S) (Function.update v e true) i0 ≤ 1 := by
              rw [guardMean, condOn_eq_bernExp_condBias]
              exact (bernExp_mono (isBias_condBias hp _ _) fun ω =>
                (indGuard_mem_Icc pt G f i0 ω).2).trans_eq (bernExp_const _ 1)
            have hnn : 0 ≤ portMissProb p U i0 * p e *
                (1 - guardMean pt G f p (insert e S) (Function.update v e true) i0) :=
              mul_nonneg (mul_nonneg hq.1 (hp e).1) (sub_nonneg.2 hm1_le1)
            rw [abs_of_nonneg hnn]
            have h1 : portMissProb p U i0 * p e *
                (1 - guardMean pt G f p (insert e S) (Function.update v e true) i0) ≤
                1 * p e * (2 * τ) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hq.2 (hp e).1) (by linarith)
                (sub_nonneg.2 hm1_le1) (by linarith [(hp e).1])
            linarith
          · rw [ite_eq_right heq, ite_eq_left heq, zero_add]
            have hdiff : trackD pt G f p (insert e S) (Function.update v e false) ((e, i0) :: U) i -
                trackD pt G f p S v U i =
                portMissProb p U i * (p e * (guardMean pt G f p (insert e S)
                  (Function.update v e true) i -
                  guardMean pt G f p (insert e S) (Function.update v e false) i)) := by
              unfold trackD; rw [portMissProb_cons_ne p e heq, hsp]; ring
            rw [hdiff]
            have hle_upd : Function.update v e false ≤ Function.update v e true := fun x => by
              by_cases hx : x = e
              · subst hx; simp
              · simp [Function.update_of_ne hx]
            have hd_nn : 0 ≤ guardMean pt G f p (insert e S) (Function.update v e true) i -
                guardMean pt G f p (insert e S) (Function.update v e false) i :=
              sub_nonneg.2 (monotone_condOn hp (insert e S) (monotone_indGuard pt G f i) hle_upd)
            rw [abs_of_nonneg (mul_nonneg hq.1 (mul_nonneg (hp e).1 hd_nn))]
            calc _ ≤ 1 * (p e * (guardMean pt G f p (insert e S) (Function.update v e true) i -
                    guardMean pt G f p (insert e S) (Function.update v e false) i)) :=
                  mul_le_mul_of_nonneg_right hq.2 (mul_nonneg (hp e).1 hd_nn)
              _ = _ := one_mul _
        have htri : |trackD pt G f p (insert e S) (Function.update v e false) ((e, i0) :: U) i -
            s - target| ≤ |trackD pt G f p S v U i - s - target| +
            |trackD pt G f p (insert e S) (Function.update v e false) ((e, i0) :: U) i -
              trackD pt G f p S v U i| := by
          have := abs_add_le (trackD pt G f p S v U i - s - target)
            (trackD pt G f p (insert e S) (Function.update v e false) ((e, i0) :: U) i -
              trackD pt G f p S v U i)
          have heq : trackD pt G f p S v U i - s - target +
              (trackD pt G f p (insert e S) (Function.update v e false) ((e, i0) :: U) i -
                trackD pt G f p S v U i) =
              trackD pt G f p (insert e S) (Function.update v e false) ((e, i0) :: U) i -
                s - target := by ring
          rwa [heq] at this
        linarith
      · rw [ite_eq_right hlarge]
        simp only [ExpTree.supExp, supMartingaleAbs, supOwnLargeDrift, supOtherLargeDrift]
        have hsp := (ExpTree.condOn_split_update p he_not (indGuard pt G f i) v).symm
        change p e * guardMean pt G f p (insert e S) (Function.update v e true) i +
          (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) i =
          guardMean pt G f p S v i at hsp
        set s1 := s + -portMissProb p U i * (guardMean pt G f p (insert e S)
          (Function.update v e true) i -
          (p e * guardMean pt G f p (insert e S) (Function.update v e true) i +
            (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) i))
        set s0 := s + -portMissProb p U i * (guardMean pt G f p (insert e S)
          (Function.update v e false) i -
          (p e * guardMean pt G f p (insert e S) (Function.update v e true) i +
            (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) i))
        have hhi := supExp_abs_trackD_sub_le_aux (hp := hp) (hτ0 := hτ0)
          (insert e S) (insert e S_ord) (Function.update v e true) U phase i s1 target
        have hlo := supExp_abs_trackD_sub_le_aux (hp := hp) (hτ0 := hτ0)
          (insert e S) (insert e S_ord) (Function.update v e false) U phase i s0 target
        have heq1 : trackD pt G f p (insert e S) (Function.update v e true) U i - s1 - target =
            trackD pt G f p S v U i - s - target := by
          dsimp only [s1, trackD]; rw [hsp]; ring
        have heq0 : trackD pt G f p (insert e S) (Function.update v e false) U i - s0 - target =
            trackD pt G f p S v U i - s - target := by
          dsimp only [s0, trackD]; rw [hsp]; ring
        rw [heq1] at hhi; rw [heq0] at hlo
        have m1 := mul_le_mul_of_nonneg_left hhi (hp e).1
        have m0 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
        calc _ ≤ _ + _ := add_le_add m1 m0
          _ = _ := by ring
    · rw [dite_eq_right hne]
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      exact supExp_abs_trackD_sub_le_aux (hp := hp) (hτ0 := hτ0)
        S S_ord v U (phase + 1) i s target
termination_by (Fintype.card E - S.card, m - phase)

/-- Own large-query drift is at most `2 τ (1/4 + 1/3 - largeSum)`. -/
private theorem supOwnLargeDrift_le_aux {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    (S : Finset E) (v : E → Bool) (phase : ℕ) (largeSum : ℝ) (i : Fin m)
    (hls : largeSum < 1 / 4 + 1 / 3) :
    supOwnLargeDrift p τ i (exploreTreeAux pt G f p τ S v phase largeSum) ≤
      2 * τ * (1 / 4 + 1 / 3 - largeSum) := by
  classical
  unfold exploreTreeAux
  by_cases hstop : Aborted pt G f p τ S v largeSum ∨ m ≤ phase
  · rw [dite_eq_left hstop, supOwnLargeDrift]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hls.le)
  · rw [dite_eq_right hstop]; dsimp only
    set i0 : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    by_cases hne : (candEdges pt G f S v i0).Nonempty
    · rw [dite_eq_left hne]
      set e := hne.choose
      have he_not : e ∉ S := notMem_of_mem_candEdges pt G f hne.choose_spec
      have _hdec := card_sub_insert_lt he_not
      by_cases hlarge : 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i0
      · rw [ite_eq_left hlarge]; simp only [supOwnLargeDrift]
        have hnab : ¬Aborted pt G f p τ S v largeSum := fun h => hstop (.inl h)
        have hls_lt : largeSum < 1 / 4 := not_le.1 fun h => hnab (.inr (.inr h))
        have hpe_lt := (large_query_bounds pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          hnab he_not hlarge).1
        have hrec := supOwnLargeDrift_le_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (Function.update v e false) phase (largeSum + p e) i
          (add_lt_add hls_lt hpe_lt)
        have hterm : (if i0 = i then 2 * τ * p e else 0) ≤ 2 * τ * p e := by
          split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (hp e).1]
        exact (add_le_add hterm hrec).trans_eq (by ring)
      · rw [ite_eq_right hlarge]; simp only [supOwnLargeDrift]
        have hhi := supOwnLargeDrift_le_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (Function.update v e true) phase largeSum i hls
        have hlo := supOwnLargeDrift_le_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (Function.update v e false) phase largeSum i hls
        have m1 := mul_le_mul_of_nonneg_left hhi (hp e).1
        have m0 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
        exact (add_le_add m1 m0).trans_eq (by ring)
    · rw [dite_eq_right hne]
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      exact supOwnLargeDrift_le_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ) S v (phase + 1) largeSum
        i hls
termination_by (Fintype.card E - S.card, m - phase)

private lemma otherPort_step_le {p a : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p < 1 / 3)
    (ha : 1 / 3 ≤ a) (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i) (i k : Fin m) (hk : 1 / 2 ≤ d k) :
    (1 / 3 : ℝ) * (if k ≠ i then p * d i else 0) ≤
      a * (3 * ∑ j ∈ univ.erase i, p * (1 - p) * (d i * d j)) := by
  have hw (j : Fin m) := mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
    (mul_nonneg (hd i) (hd j))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha
    (mul_nonneg (by norm_num) (sum_nonneg fun j _ => hw j)))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  split_ifs with hki
  · have lower : 1 / 3 ≤ (1 - p) * d k := by
      exact (show (1 : ℝ) / 3 ≤ (2 / 3) * (1 / 2) by norm_num).trans
        (mul_le_mul (by linarith only [hp']) hk (by norm_num) (sub_nonneg.mpr hp.2))
    have h := mul_le_mul_of_nonneg_left lower (mul_nonneg hp.1 (hd i))
    have hs := single_le_sum (f := fun j => p * (1 - p) * (d i * d j))
      (fun j _ => hw j) (mem_erase.mpr ⟨hki, mem_univ k⟩)
    linear_combination 3 * h + 3 * hs
  · exact mul_nonneg (by norm_num) (sum_nonneg fun j _ => hw j)

/-- Other-port large-query drift is bounded by
`9 * ∑_{j ≠ i} normCovSum (guardMean i) (guardMean j)` using density `1/3`, `1 - p e ≥ 2/3`, and
`Δ m_j ≥ 1/2`. -/
private theorem supOtherLargeDrift_le_aux {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    (S : Finset E) (v : E → Bool) (phase : ℕ) (largeSum acc : ℝ) (i : Fin m)
    (hls0 : 0 ≤ largeSum) (hacc : 1 - largeSum ≤ acc) (hls : largeSum < 1 / 4 + 1 / 3) :
    let t := exploreTreeAux pt G f p τ S v phase largeSum
    (1 / 3 : ℝ) * supOtherLargeDrift pt G f p i S v t ≤
      acc * (3 * ∑ j ∈ univ.erase i,
        ExpTree.normCovSum p (fun S' v' => guardMean pt G f p S' v' i)
          (fun S' v' => guardMean pt G f p S' v' j) S v t) := by
  classical
  dsimp only
  unfold exploreTreeAux
  by_cases hstop : Aborted pt G f p τ S v largeSum ∨ m ≤ phase
  · rw [dite_eq_left hstop]; simp [supOtherLargeDrift, ExpTree.normCovSum]
  · rw [dite_eq_right hstop]; dsimp only
    set i0 : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    by_cases hne : (candEdges pt G f S v i0).Nonempty
    · rw [dite_eq_left hne]
      set e := hne.choose
      have he_not : e ∉ S := notMem_of_mem_candEdges pt G f hne.choose_spec
      have _hdec := card_sub_insert_lt he_not
      have hacc_ge : (1 / 3 : ℝ) ≤ acc := by linarith
      have hacc_nn : 0 ≤ acc := by linarith
      have hle_upd : Function.update v e false ≤ Function.update v e true := fun x => by
        by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update_of_ne hx]
      have hcov_step_nn : ∀ j : Fin m, 0 ≤ p e * (1 - p e) *
          ((guardMean pt G f p (insert e S) (Function.update v e true) i -
            guardMean pt G f p (insert e S) (Function.update v e false) i) *
           (guardMean pt G f p (insert e S) (Function.update v e true) j -
            guardMean pt G f p (insert e S) (Function.update v e false) j)) := fun j =>
        mul_nonneg (mul_nonneg (hp e).1 (sub_nonneg.2 (hp e).2))
          (mul_nonneg
            (sub_nonneg.2 (monotone_condOn hp (insert e S) (monotone_indGuard pt G f i) hle_upd))
            (sub_nonneg.2 (monotone_condOn hp (insert e S) (monotone_indGuard pt G f j) hle_upd)))
      by_cases hlarge : 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i0
      · rw [ite_eq_left hlarge]
        simp only [supOtherLargeDrift, ExpTree.normCovSum, sum_add_distrib, ← mul_sum]
        have hnab : ¬Aborted pt G f p τ S v largeSum := fun h => hstop (.inl h)
        have hls_lt : largeSum < 1 / 4 := not_le.1 fun h => hnab (.inr (.inr h))
        obtain ⟨hpe_lt, hdm_ge⟩ := large_query_bounds pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          hnab he_not hlarge
        have hacc' : 1 - (largeSum + p e) ≤ acc * (1 - p e) := by
          have h1 := mul_le_mul_of_nonneg_right hacc (sub_nonneg.2 (hp e).2)
          have h2 : 0 ≤ largeSum * p e := mul_nonneg hls0 (hp e).1
          linarith
        have hrec := supOtherLargeDrift_le_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (Function.update v e false) phase (largeSum + p e) (acc * (1 - p e)) i
          (add_nonneg hls0 (hp e).1) hacc' (by linarith)
        have hstep_le := otherPort_step_le (hp e) hpe_lt hacc_ge
          (fun j => guardMean pt G f p (insert e S) (Function.update v e true) j -
            guardMean pt G f p (insert e S) (Function.update v e false) j)
          (fun j => sub_nonneg.mpr (monotone_condOn hp _ (monotone_indGuard pt G f j) hle_upd))
          i i0 hdm_ge
        have hhi_nn : 0 ≤ acc * (3 * (p e * ∑ j ∈ univ.erase i,
            ExpTree.normCovSum p (fun S' v' => guardMean pt G f p S' v' i)
              (fun S' v' => guardMean pt G f p S' v' j)
              (insert e S) (Function.update v e true)
              (exploreTreeAux pt G f p τ (insert e S) (Function.update v e true) phase
                (largeSum + p e)))) :=
          mul_nonneg hacc_nn (mul_nonneg (by norm_num) (mul_nonneg (hp e).1
            (sum_nonneg fun j _ => normCovSum_condOn_nonneg hp (monotone_indGuard pt G f i)
              (monotone_indGuard pt G f j) _ _ _)))
        calc (1 / 3 : ℝ) * (_ + _)
            = (1 / 3 : ℝ) * _ + (1 / 3 : ℝ) * _ := mul_add ..
          _ ≤ acc * (3 * _) + acc * (1 - p e) * (3 * _) := add_le_add hstep_le hrec
          _ ≤ acc * (3 * _) + acc * (1 - p e) * (3 * _) + _ := le_add_of_nonneg_right hhi_nn
          _ = _ := by simp only [← mul_sum]; ring
      · rw [ite_eq_right hlarge]
        simp only [supOtherLargeDrift, ExpTree.normCovSum, sum_add_distrib, ← mul_sum]
        have hhi := supOtherLargeDrift_le_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (Function.update v e true) phase largeSum acc i hls0 hacc hls
        have hlo := supOtherLargeDrift_le_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (Function.update v e false) phase largeSum acc i hls0 hacc hls
        have h0_nn : 0 ≤ acc * (3 * ∑ j ∈ univ.erase i, p e * (1 - p e) *
            ((guardMean pt G f p (insert e S) (Function.update v e true) i -
              guardMean pt G f p (insert e S) (Function.update v e false) i) *
             (guardMean pt G f p (insert e S) (Function.update v e true) j -
              guardMean pt G f p (insert e S) (Function.update v e false) j))) :=
          mul_nonneg hacc_nn (mul_nonneg (by norm_num) (sum_nonneg fun j _ => hcov_step_nn j))
        have m1 := mul_le_mul_of_nonneg_left hhi (hp e).1
        have m0 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
        calc (1 / 3 : ℝ) * (p e * _ + (1 - p e) * _)
            = p e * ((1 / 3 : ℝ) * _) + (1 - p e) * ((1 / 3 : ℝ) * _) := by ring
          _ ≤ p e * _ + (1 - p e) * _ := add_le_add m1 m0
          _ ≤ p e * _ + (1 - p e) * _ + _ := le_add_of_nonneg_right h0_nn
          _ = _ := by simp only [← mul_sum]; ring
    · rw [dite_eq_right hne]
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      exact supOtherLargeDrift_le_aux (hp := hp) (hτ0 := hτ0) (hτ := hτ)
        S v (phase + 1) largeSum acc i hls0 hacc hls
termination_by (Fintype.card E - S.card, m - phase)

open scoped Classical in
/-- Pointwise relation along `exploreTreeAux` starting from `ClosedBelow S v phase`:
at every leaf, either `Aborted` or `guardMean i = 0`. -/
private theorem supExp_portHit_le_trackD_add_abort_aux {hp : IsBias p}
    (S S_ord : Finset E) (v : E → Bool) (U : List (E × Fin m)) (phase : ℕ)
    (hcb : ClosedBelow pt G f S v phase) (i : Fin m) (t_i : ℝ) (hti : t_i ∈ Set.Icc (0 : ℝ) 1) :
    let t := exploreTreeAux pt G f p τ S v phase (largeWeightSum p U)
    ExpTree.supExp p (fun _ _ _ U' => |portHitProb p U' i - t_i|) S S_ord v U t ≤
      ExpTree.supExp p (fun S' _ v' U' => |trackD pt G f p S' v' U' i - (1 - t_i)|) S S_ord v U t +
      ExpTree.supExp p
        (fun S' _ v' U' => if Aborted pt G f p τ S' v' (largeWeightSum p U') then 1 else 0)
        S S_ord v U t := by
  classical
  dsimp only
  unfold exploreTreeAux
  by_cases hstop : Aborted pt G f p τ S v (largeWeightSum p U) ∨ m ≤ phase
  · rw [dite_eq_left hstop]
    simp only [ExpTree.supExp]
    by_cases hab : Aborted pt G f p τ S v (largeWeightSum p U)
    · rw [ite_eq_left hab]
      have hhit := portHitProb_mem_Icc hp U i
      have habs : |portHitProb p U i - t_i| ≤ 1 := abs_le.2 ⟨by linarith [hhit.1, hti.2],
        by linarith [hhit.2, hti.1]⟩
      linarith [abs_nonneg (trackD pt G f p S v U i - (1 - t_i))]
    · rw [ite_eq_right hab, add_zero]
      have hmph : m ≤ phase := hstop.resolve_left hab
      have hcb_m : ClosedBelow pt G f S v m := fun j hj => hcb j (lt_of_lt_of_le hj hmph)
      have hgm0 := guardMean_eq_zero_of_closedBelow pt G f p τ (hp := hp) hcb_m hab i
      have hEq : trackD pt G f p S v U i - (1 - t_i) = -(portHitProb p U i - t_i) := by
        unfold trackD portHitProb; rw [hgm0]; ring
      rw [hEq, abs_neg]
  · rw [dite_eq_right hstop]; dsimp only
    set i0 : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    by_cases hne : (candEdges pt G f S v i0).Nonempty
    · rw [dite_eq_left hne]
      set e := hne.choose
      have he_not : e ∉ S := notMem_of_mem_candEdges pt G f hne.choose_spec
      have _hdec := card_sub_insert_lt he_not
      by_cases hlarge : 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i0
      · rw [ite_eq_left hlarge]; simp only [ExpTree.supExp]
        have hls_eq : largeWeightSum p U + p e = largeWeightSum p ((e, i0) :: U) := by
          rw [largeWeightSum_cons]; ring
        rw [hls_eq]
        exact supExp_portHit_le_trackD_add_abort_aux (hp := hp)
          (insert e S) S_ord (Function.update v e false) ((e, i0) :: U) phase
          (closedBelow_insert pt G f hcb he_not false) i t_i hti
      · rw [ite_eq_right hlarge]; simp only [ExpTree.supExp]
        have hhi := supExp_portHit_le_trackD_add_abort_aux (hp := hp)
          (insert e S) (insert e S_ord) (Function.update v e true) U phase
          (closedBelow_insert pt G f hcb he_not true) i t_i hti
        have hlo := supExp_portHit_le_trackD_add_abort_aux (hp := hp)
          (insert e S) (insert e S_ord) (Function.update v e false) U phase
          (closedBelow_insert pt G f hcb he_not false) i t_i hti
        have m1 := mul_le_mul_of_nonneg_left hhi (hp e).1
        have m0 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
        linarith
    · rw [dite_eq_right hne]
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      have hcb' : ClosedBelow pt G f S v (phase + 1) := fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
        · exact hcb j hlt
        · have hj_eq : j = i0 := Fin.ext heq
          rw [hj_eq]; exact not_nonempty_iff_eq_empty.1 hne
      exact supExp_portHit_le_trackD_add_abort_aux (hp := hp) S S_ord v U (phase + 1) hcb' i t_i hti
termination_by (Fintype.card E - S.card, m - phase)

private theorem portHit_tracking_le [Finite T] {hp : IsBias p} {hτ0 : 0 < τ}
    {hτ : τ ≤ 1 / 32} (hhyp : pt.ContactHyp (G.termLaw f p) τ)
    (hsum_t : ∑ i : Fin m, bernExp p (indGuard pt G f i) ≤ 1 / 16) (i : Fin m) :
      ExpTree.supExp p (fun _ _ _ U' => |portHitProb p U' i - bernExp p (indGuard pt G f i)|)
        (detSet p) (detSet p) (detVal p) [] (exploreTree pt G f p τ) ≤
      (400 * (m : ℝ) * τ + 24 * τ ^ 2) + 25 * τ + 2 * τ +
      9 * ∑ j ∈ univ.erase i, bernCov p (indGuard pt G f i) (indGuard pt G f j) := by
  classical
  set t := exploreTree pt G f p τ
  have ht_val : t.Valid (detSet p) := exploreTree_valid pt G f p τ
  have hab := supExp_abort_le pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ) hhyp hsum_t
  have hti : bernExp p (indGuard pt G f i) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨bernExp_nonneg hp fun ω => (indGuard_mem_Icc pt G f i ω).1,
      (bernExp_mono hp fun ω => (indGuard_mem_Icc pt G f i ω).2).trans_eq (bernExp_const _ 1)⟩
  have h1 := supExp_portHit_le_trackD_add_abort_aux pt G f p τ (hp := hp)
    (detSet p) (detSet p) (detVal p) [] 0 (fun j hj => absurd hj (Nat.not_lt_zero _)) i
    (bernExp p (indGuard pt G f i)) hti
  have h2 := supExp_abs_trackD_sub_le_aux pt G f p τ (hp := hp) (hτ0 := hτ0)
    (detSet p) (detSet p) (detVal p) [] 0 i 0 (1 - bernExp p (indGuard pt G f i))
  dsimp only at h2
  have hD0 : trackD pt G f p (detSet p) (detVal p) [] i - 0 -
      (1 - bernExp p (indGuard pt G f i)) = 0 := by
    unfold trackD guardMean; rw [portMissProb_nil, condOn_detSet]; ring
  rw [hD0, abs_zero, zero_add] at h2
  have hmart := supMartingaleAbs_guardMean_le pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
    hhyp (fun _ _ U' => -portMissProb p U' i) (fun _ _ U' => by
      rw [abs_neg, abs_of_nonneg (portMissProb_mem_Icc hp U' i).1]
      exact (portMissProb_mem_Icc hp U' i).2) i
  have hown := supOwnLargeDrift_le_aux pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
    (detSet p) (detVal p) 0 0 i (by norm_num)
  have hoth := supOtherLargeDrift_le_aux pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
    (detSet p) (detVal p) 0 0 1 i le_rfl (by norm_num) (by norm_num)
  have hcov_le : ∑ j ∈ univ.erase i,
      ExpTree.normCovSum p (fun S' v' => guardMean pt G f p S' v' i)
        (fun S' v' => guardMean pt G f p S' v' j) (detSet p) (detVal p) t ≤
      ∑ j ∈ univ.erase i, bernCov p (indGuard pt G f i) (indGuard pt G f j) :=
    sum_le_sum fun j _ => normCovSum_condOn_le_bernCov_det hp
      (monotone_indGuard pt G f i) (monotone_indGuard pt G f j) ht_val
  change ExpTree.supExp p
      (fun _ _ _ U' => |portHitProb p U' i - bernExp p (indGuard pt G f i)|)
      (detSet p) (detSet p) (detVal p) [] t ≤
    ExpTree.supExp p
      (fun S' _ v' U' => |trackD pt G f p S' v' U' i - (1 - bernExp p (indGuard pt G f i))|)
      (detSet p) (detSet p) (detVal p) [] t +
    ExpTree.supExp p
      (fun S' _ v' U' => if Aborted pt G f p τ S' v' (largeWeightSum p U') then 1 else 0)
      (detSet p) (detSet p) (detVal p) [] t at h1
  change ExpTree.supExp p
      (fun S' _ v' U' => |trackD pt G f p S' v' U' i - (1 - bernExp p (indGuard pt G f i))|)
      (detSet p) (detSet p) (detVal p) [] t ≤
    supMartingaleAbs p (fun S' v' => guardMean pt G f p S' v' i)
      (fun _ _ U' => -portMissProb p U' i) (detSet p) (detVal p) [] 0 t +
    supOwnLargeDrift p τ i t + supOtherLargeDrift pt G f p i (detSet p) (detVal p) t at h2
  change supOwnLargeDrift p τ i t ≤ 2 * τ * (1 / 4 + 1 / 3 - 0) at hown
  change (1 / 3 : ℝ) * supOtherLargeDrift pt G f p i (detSet p) (detVal p) t ≤
    1 * (3 * ∑ j ∈ univ.erase i,
      ExpTree.normCovSum p (fun S' v' => guardMean pt G f p S' v' i)
        (fun S' v' => guardMean pt G f p S' v' j) (detSet p) (detVal p) t) at hoth
  linarith only [h1, h2, hmart, hown, hoth, hab, hcov_le, hτ0]

/-- **Tracking bound**:
`∑ i, E_sup |s_i(Z) - t_i| ≤ 500 * m ^ 2 * τ`. -/
theorem sum_supExp_abs_portHit_sub_guard_le [Finite T] {hp : IsBias p} {hτ0 : 0 < τ}
    {hτ : τ ≤ 1 / 32} (hhyp : pt.ContactHyp (G.termLaw f p) τ)
    (hsum_t : ∑ i : Fin m, bernExp p (indGuard pt G f i) ≤ 1 / 16) :
    ∑ i : Fin m, ExpTree.supExp p
      (fun _ _ _ U' => |portHitProb p U' i - bernExp p (indGuard pt G f i)|)
      (detSet p) (detSet p) (detVal p) [] (exploreTree pt G f p τ) ≤ 500 * (m : ℝ) ^ 2 * τ := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  set t := exploreTree pt G f p τ
  have hper_i := portHit_tracking_le pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ) hhyp hsum_t
  have hcov_sym : ∑ i : Fin m, ∑ j ∈ univ.erase i, bernCov p (indGuard pt G f i)
      (indGuard pt G f j) =
      2 * ∑ i : Fin m, ∑ j : Fin m with i < j, bernCov p (indGuard pt G f i)
        (indGuard pt G f j) := by
    have hsplit : ∀ i : Fin m, ∑ j ∈ univ.erase i, bernCov p (indGuard pt G f i)
        (indGuard pt G f j) =
        (∑ j : Fin m with i < j, bernCov p (indGuard pt G f i) (indGuard pt G f j)) +
        (∑ j : Fin m with j < i, bernCov p (indGuard pt G f i) (indGuard pt G f j)) := fun i => by
      have hu : univ.erase i = (univ.filter fun j : Fin m => i < j) ∪
          (univ.filter fun j : Fin m => j < i) := by
        ext j; simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
        exact ⟨fun h => lt_or_gt_of_ne h.symm, fun h => h.elim ne_of_gt ne_of_lt⟩
      have hd : Disjoint (univ.filter fun j : Fin m => i < j)
          (univ.filter fun j : Fin m => j < i) :=
        disjoint_filter.2 fun _ _ h1 h2 => lt_asymm h1 h2
      rw [hu, sum_union hd]
    simp_rw [hsplit, sum_add_distrib]
    have hswap : ∑ i : Fin m, ∑ j : Fin m with j < i, bernCov p (indGuard pt G f i)
        (indGuard pt G f j) =
        ∑ j : Fin m, ∑ i : Fin m with j < i, bernCov p (indGuard pt G f j)
          (indGuard pt G f i) := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      split_ifs
      · unfold bernCov
        have hmul : bernExp p (fun ω => indGuard pt G f i ω * indGuard pt G f j ω) =
            bernExp p (fun ω => indGuard pt G f j ω * indGuard pt G f i ω) :=
          bernExp_congr p fun ω => mul_comm _ _
        rw [hmul, mul_comm (bernExp p (indGuard pt G f i))]
      · rfl
    rw [hswap]; ring
  have hsum_cov : ∑ i : Fin m, ∑ j : Fin m with i < j,
      bernCov p (indGuard pt G f i) (indGuard pt G f j) ≤ τ ^ 4 := by
    have h1 : 0 ≤ ∑ j : Fin m, (lawProb (G.termLaw f p) (pt.splitEvent j) +
        lawProb (G.termLaw f p) (pt.leakEvent j)) :=
      sum_nonneg fun j _ => add_nonneg (lawProb_nonneg (G.termLaw_nonneg f hp) _)
        (lawProb_nonneg (G.termLaw_nonneg f hp) _)
    have hcov_eq : ∀ j k : Fin m, pt.guardCov (G.termLaw f p) j k =
        bernCov p (indGuard pt G f j) (indGuard pt G f k) := fun j k => by
      rw [PortTriple.guardCov_termLaw]; rfl
    unfold PortTriple.ContactHyp at hhyp
    simp_rw [hcov_eq] at hhyp
    linarith
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm_pos
  have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hτ2 : τ ^ 2 ≤ τ := by nlinarith
  have hτ4 : τ ^ 4 ≤ τ := by nlinarith [sq_nonneg τ]
  calc ∑ i : Fin m, ExpTree.supExp p
        (fun _ _ _ U' => |portHitProb p U' i - bernExp p (indGuard pt G f i)|)
        (detSet p) (detSet p) (detVal p) [] t
      ≤ ∑ i : Fin m, ((400 * (m : ℝ) * τ + 24 * τ ^ 2) + 25 * τ + 2 * τ +
          9 * ∑ j ∈ univ.erase i, bernCov p (indGuard pt G f i) (indGuard pt G f j)) :=
        sum_le_sum fun i _ => hper_i i
    _ = (m : ℝ) * (400 * (m : ℝ) * τ + 24 * τ ^ 2 + 27 * τ) +
        9 * ∑ i : Fin m, ∑ j ∈ univ.erase i,
          bernCov p (indGuard pt G f i) (indGuard pt G f j) := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_sum]; ring
    _ ≤ (m : ℝ) * (400 * (m : ℝ) * τ + 24 * τ + 27 * τ) + 18 * τ ^ 4 := by
        rw [hcov_sym]
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        nlinarith
    _ ≤ 500 * (m : ℝ) ^ 2 * τ := by nlinarith

end Percolation.SiteTrigger
