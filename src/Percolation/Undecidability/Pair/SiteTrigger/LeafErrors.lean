/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.LeafCoupling
public import Percolation.Undecidability.Pair.SiteTrigger.GuardFailure
public import Percolation.Undecidability.Pair.SiteTrigger.PairTests

/-!
# Observation errors at a leaf

We bound the probability of a mismatch by missed guards, false positives and leaks. Conditioning
and the finite leaf sum turn this into bounds on expectations and covariances.
See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteTrigger

/-- Raw port-hit probability at leaf `r` equals `portHitProb p r.supList i`. -/
private lemma rawHitProb_eq_portHitProb {m : ℕ} {E : Type*}
    (p : E → ℝ) (r : SupLeafRec m E) (i : Fin m) :
    bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
      (fun σ => if ∃ s : Fin (portEdges r i).length, σ ⟨i, s⟩ = true then (1 : ℝ) else 0) =
      portHitProb p r.supList i := by
  let eqv0 : (RawSiteIdx r → Bool) ≃ ((j : Fin m) → Fin (portEdges r j).length → Bool) :=
    { toFun := fun σ j s => σ ⟨j, s⟩
      invFun := fun τ u => τ u.1 u.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [bernExp, ← Equiv.sum_comp eqv0.symm]
  have hterm : ∀ τ : (j : Fin m) → Fin (portEdges r j).length → Bool,
      bernWeight (fun u : RawSiteIdx r => p (rawSiteEdge r u)) (eqv0.symm τ) *
        (if ∃ s, (eqv0.symm τ) ⟨i, s⟩ = true then (1 : ℝ) else 0) =
      ∏ j : Fin m, (bernWeight (fun s => p (rawSiteEdge r ⟨j, s⟩)) (τ j) *
        if j = i then (if ∃ s, τ j s = true then (1 : ℝ) else 0) else 1) := fun τ => by
    rw [bernWeight, Fintype.prod_sigma, prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hji => ite_eq_right hji) (fun h => absurd (mem_univ i) h),
      ite_eq_left rfl]
    rfl
  rw [Finset.sum_congr rfl fun τ _ => hterm τ,
    ← Fintype.prod_sum (fun j τj => bernWeight (fun s => p (rawSiteEdge r ⟨j, s⟩)) τj *
      if j = i then (if ∃ s, τj s = true then (1 : ℝ) else 0) else 1)]
  have hfac : ∀ j : Fin m,
      ∑ τj : Fin (portEdges r j).length → Bool,
        bernWeight (fun s => p (rawSiteEdge r ⟨j, s⟩)) τj *
          (if j = i then (if ∃ s, τj s = true then (1 : ℝ) else 0) else 1) =
      if j = i then portHitProb p r.supList i else 1 := fun j => by
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte]
      have hsum1 := sum_bernWeight (fun s => p (rawSiteEdge r ⟨j, s⟩))
      have hbf : bernWeight (fun s => p (rawSiteEdge r ⟨j, s⟩)) (fun _ => false) =
          portMissProb p r.supList j := by
        have h1 : ∏ s : Fin (portEdges r j).length, (1 - p (rawSiteEdge r ⟨j, s⟩)) =
            ((portEdges r j).map fun e => 1 - p e).prod := by
          rw [← Fin.prod_univ_getElem]
          exact Fintype.prod_equiv (finCongr (List.length_map _).symm) _ _ fun s => by
            simp [rawSiteEdge, finCongr]
        simpa [bernWeight, portMissProb, portEdges, List.map_map, Function.comp_def] using h1
      have hadd : ∑ τj, bernWeight (fun s => p (rawSiteEdge r ⟨j, s⟩)) τj *
          (if ∃ s, τj s = true then (1 : ℝ) else 0) +
          bernWeight (fun s => p (rawSiteEdge r ⟨j, s⟩)) (fun _ => false) = 1 := by
        rw [← sum_erase_add _ _ (mem_univ (fun _ => false))]
        have hz : bernWeight (fun s => p (rawSiteEdge r ⟨j, s⟩)) (fun _ => false) *
            (if ∃ s : Fin (portEdges r j).length, false = true then (1 : ℝ) else 0) = 0 := by simp
        rw [hz, add_zero]
        have h1 : ∑ τj ∈ univ.erase (fun _ => false),
            bernWeight (fun s => p (rawSiteEdge r ⟨j, s⟩)) τj *
              (if ∃ s, τj s = true then (1 : ℝ) else 0) =
            ∑ τj ∈ univ.erase (fun _ => false),
              bernWeight (fun s => p (rawSiteEdge r ⟨j, s⟩)) τj :=
          sum_congr rfl fun τj hτj => by
            have hex : ∃ s, τj s = true := by
              by_contra h; push Not at h
              exact (mem_erase.1 hτj).1 (funext fun s => Bool.eq_false_iff.2 (h s))
            rw [ite_eq_left hex, mul_one]
        rw [h1, sum_erase_add _ _ (mem_univ (fun _ => false)), hsum1]
      unfold portHitProb; linarith
    · simp [hj, sum_bernWeight]
  simp_rw [hfac]
  rw [Finset.prod_eq_single i (fun j _ hji => ite_eq_right hji) (fun h => absurd (mem_univ i) h),
    ite_eq_left rfl]

open Classical in
/-- Per-leaf raw disagreement probability is bounded by guard mismatches plus leaks. -/
theorem rawDisProb_le_sum {m : ℕ} {T V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (pt : PortTriple m T) (G : Network V E) (f : T → V)
    {p : E → ℝ} (hp : IsBias p) {r : SupLeafRec m E} (hr : LeafInv pt G f p r) :
    bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
        (fun σ => if pt.obs G f (recon hr σ) ≠ leafBaseObs pt G f r σ then (1 : ℝ) else 0) ≤
      (∑ i : Fin m, bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
        (fun σ => if (∃ s, σ ⟨i, s⟩ = true) ∧
            ¬G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) then (1 : ℝ) else 0)) +
      (∑ i : Fin m, bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
        (fun σ => if ¬(∃ s, σ ⟨i, s⟩ = true) ∧
            G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) then (1 : ℝ) else 0)) +
      (∑ i : Fin m, condOn p r.ordSet
        (fun ω => if G.termPartition f ω ∈ pt.leakEvent i then (1 : ℝ) else 0) r.baseVal) := by
  have hleak_rw : ∀ i : Fin m,
      condOn p r.ordSet
        (fun ω => if G.termPartition f ω ∈ pt.leakEvent i then (1 : ℝ) else 0) r.baseVal =
      bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
        (fun σ => if G.termPartition f (recon hr σ) ∈ pt.leakEvent i then (1 : ℝ) else 0) :=
    fun i => (bernExp_recon_eq_condOn hr _).symm
  simp_rw [hleak_rw, ← bernExp_finset_sum, ← bernExp_add]
  refine bernExp_mono (fun _ => hp _) fun σ => ?_
  by_cases hne : pt.obs G f (recon hr σ) ≠ leafBaseObs pt G f r σ
  · rw [ite_eq_left hne]
    by_contra hlt
    rw [not_le] at hlt
    have hnn1 : ∀ i, 0 ≤ (if (∃ s, σ ⟨i, s⟩ = true) ∧
        ¬G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) then (1 : ℝ) else 0) :=
      fun _ => by split_ifs <;> norm_num
    have hnn2 : ∀ i, 0 ≤ (if ¬(∃ s, σ ⟨i, s⟩ = true) ∧
        G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) then (1 : ℝ) else 0) :=
      fun _ => by split_ifs <;> norm_num
    have hnn3 : ∀ i, 0 ≤ (if G.termPartition f (recon hr σ) ∈ pt.leakEvent i
        then (1 : ℝ) else 0) := fun _ => by split_ifs <;> norm_num
    have hs1 : 0 ≤ ∑ i : Fin m, if (∃ s, σ ⟨i, s⟩ = true) ∧
        ¬G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) then (1 : ℝ) else 0 :=
      sum_nonneg fun i _ => hnn1 i
    have hs2 : 0 ≤ ∑ i : Fin m, if ¬(∃ s, σ ⟨i, s⟩ = true) ∧
        G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) then (1 : ℝ) else 0 :=
      sum_nonneg fun i _ => hnn2 i
    have hs3 : 0 ≤ ∑ i : Fin m, if G.termPartition f (recon hr σ) ∈ pt.leakEvent i
        then (1 : ℝ) else 0 := sum_nonneg fun i _ => hnn3 i
    have hguard : ∀ i : Fin m, G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) ↔
        ∃ s : Fin (portEdges r i).length, σ ⟨i, s⟩ = true := fun i => ⟨fun hG => by
      by_contra hnH
      have hge : (1 : ℝ) ≤ ∑ j : Fin m,
          if ¬(∃ s, σ ⟨j, s⟩ = true) ∧
            G.conn (recon hr σ) (f (pt.B j)) (f (pt.A j)) then 1 else 0 :=
        (by simp [hnH, hG] : (1 : ℝ) ≤ _).trans (single_le_sum (fun j _ => hnn2 j) (mem_univ i))
      linarith, fun hH => by
      by_contra hnG
      have hge : (1 : ℝ) ≤ ∑ j : Fin m,
          if (∃ s, σ ⟨j, s⟩ = true) ∧
            ¬G.conn (recon hr σ) (f (pt.B j)) (f (pt.A j)) then 1 else 0 :=
        (by simp [hH, hnG] : (1 : ℝ) ≤ _).trans (single_le_sum (fun j _ => hnn1 j) (mem_univ i))
      linarith⟩
    have hnoleak : ∀ i : Fin m, ¬G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) →
        (∀ j : Fin m, j ≠ i → ¬G.conn (recon hr σ) (f (pt.B i)) (f (pt.B j))) ∧
        (∀ l ∈ pt.L, ¬G.conn (recon hr σ) (f (pt.B i)) (f l)) := fun i hng =>
      ⟨fun j hji hbj => by
        have hlk : G.termPartition f (recon hr σ) ∈ pt.leakEvent i := ⟨hng, .inl ⟨j, hji, hbj⟩⟩
        have hge : (1 : ℝ) ≤ ∑ k : Fin m,
            if G.termPartition f (recon hr σ) ∈ pt.leakEvent k then 1 else 0 :=
          (by simp [hlk] : (1 : ℝ) ≤ _).trans (single_le_sum (fun k _ => hnn3 k) (mem_univ i))
        linarith,
       fun l hl hbl => by
        have hlk : G.termPartition f (recon hr σ) ∈ pt.leakEvent i := ⟨hng, .inr ⟨l, hl, hbl⟩⟩
        have hge : (1 : ℝ) ≤ ∑ k : Fin m,
            if G.termPartition f (recon hr σ) ∈ pt.leakEvent k then 1 else 0 :=
          (by simp [hlk] : (1 : ℝ) ≤ _).trans (single_le_sum (fun k _ => hnn3 k) (mem_univ i))
        linarith⟩
    exact hne (obs_recon_eq_leafBaseObs hr σ hguard hnoleak)
  · rw [ite_eq_right hne]
    exact add_nonneg (add_nonneg
      (sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (sum_nonneg fun _ _ => by split_ifs <;> norm_num))
      (sum_nonneg fun _ _ => by split_ifs <;> norm_num)

open Classical in
/-- Per-leaf sum of `Pr(H_i = 1, G_i = 0)` is bounded by `largeFailSum`. -/
theorem rawFail1_le_largeFailSum {m : ℕ} {T V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (pt : PortTriple m T) (G : Network V E) (f : T → V)
    {p : E → ℝ} (hp : IsBias p) {r : SupLeafRec m E} (hr : LeafInv pt G f p r) :
    (∑ i : Fin m, bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
      (fun σ => if (∃ s, σ ⟨i, s⟩ = true) ∧
          ¬G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) then (1 : ℝ) else 0)) ≤
      largeFailSum pt G f p r.ordSet r.baseVal r.supList := by
  have hpart : ∀ (L : List (E × Fin m)) (F : E × Fin m → ℝ),
      (L.map F).sum = ∑ i : Fin m, ((L.filter fun x => decide (x.2 = i)).map F).sum := by
    intro L F
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, ih]
      have hite : ∀ i : Fin m,
          (((x :: xs).filter fun y => decide (y.2 = i)).map F).sum =
          (if x.2 = i then F x else 0) +
            ((xs.filter fun y => decide (y.2 = i)).map F).sum := fun i => by
        by_cases h : x.2 = i <;> simp [h]
      simp_rw [hite, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have hlf_eq : largeFailSum pt G f p r.ordSet r.baseVal r.supList =
      ∑ i : Fin m, ∑ s : Fin (portEdges r i).length,
        bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
          (fun σ => if σ ⟨i, s⟩ = true ∧
            ¬G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) then (1 : ℝ) else 0) := by
    unfold largeFailSum
    rw [hpart]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_getElem (l := (r.supList.filter fun x => decide (x.2 = i)).map _)]
    have hfilt : (r.supList.filter fun x => decide (x.2 = i)).map Prod.fst = portEdges r i :=
      congrArg (List.map Prod.fst) (List.filter_congr fun _ _ => rfl)
    have hlen : ((r.supList.filter fun x => decide (x.2 = i)).map
        (fun x => condOn p r.ordSet
          (fun ω => if ω x.1 = true ∧ ¬G.conn ω (f (pt.B x.2)) (f (pt.A x.2)) then 1 else 0)
          r.baseVal)).length = (portEdges r i).length := by
      rw [← hfilt, List.length_map, List.length_map]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun s => ?_
    have hs_lt : s.val < (r.supList.filter fun x => decide (x.2 = i)).length := by
      have := s.isLt; simp only [List.length_map] at this; exact this
    have hs_mem : (r.supList.filter fun x => decide (x.2 = i))[s.val]'hs_lt ∈
        r.supList.filter fun x => decide (x.2 = i) := List.getElem_mem _
    have hs_i : ((r.supList.filter fun x => decide (x.2 = i))[s.val]'hs_lt).2 = i :=
      of_decide_eq_true (List.mem_filter.1 hs_mem).2
    have hs_e : ((r.supList.filter fun x => decide (x.2 = i))[s.val]'hs_lt).1 =
        rawSiteEdge r ⟨i, finCongr hlen s⟩ := by
      unfold rawSiteEdge
      have hs_lt' : s.val < ((r.supList.filter fun x => decide (x.2 = i)).map Prod.fst).length := by
        simp [hs_lt]
      rw [← List.getElem_map (f := Prod.fst) (i := s.val) (h := hs_lt')]
      exact List.getElem_of_eq hfilt hs_lt'
    rw [List.getElem_map, hs_i, hs_e, ← bernExp_recon_eq_condOn hr]
    refine bernExp_congr _ fun σ => ?_
    rw [recon_rawSiteEdge hr σ ⟨i, finCongr hlen s⟩]
  rw [hlf_eq]
  refine sum_le_sum fun i _ => ?_
  rw [← bernExp_finset_sum]
  refine bernExp_mono (fun _ => hp _) fun σ => ?_
  by_cases h : (∃ s, σ ⟨i, s⟩ = true) ∧ ¬G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i))
  · obtain ⟨⟨s₀, hs₀⟩, hng⟩ := h
    rw [ite_eq_left ⟨⟨s₀, hs₀⟩, hng⟩]
    have hnn : ∀ s : Fin (portEdges r i).length,
        0 ≤ (if σ ⟨i, s⟩ = true ∧ ¬G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i))
          then (1 : ℝ) else 0) := fun _ => by split_ifs <;> norm_num
    exact (by simp [hs₀, hng] : (1 : ℝ) ≤ _).trans
      (single_le_sum (fun s _ => hnn s) (mem_univ s₀))
  · rw [ite_eq_right h]
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

open Classical in
/-- Per-leaf identity `Pr(H_i = 0, G_i = 1) = E[G_i] - s_i + Pr(H_i = 1, G_i = 0)`. -/
theorem rawFail2_eq_sub_add {m : ℕ} {T V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (pt : PortTriple m T) (G : Network V E) (f : T → V)
    (p : E → ℝ) {r : SupLeafRec m E} (hr : LeafInv pt G f p r) (i : Fin m) :
    bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
        (fun σ => if ¬(∃ s, σ ⟨i, s⟩ = true) ∧
            G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) then (1 : ℝ) else 0) =
      condOn p r.ordSet (indGuard pt G f i) r.baseVal - portHitProb p r.supList i +
      bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
        (fun σ => if (∃ s, σ ⟨i, s⟩ = true) ∧
            ¬G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) then (1 : ℝ) else 0) := by
  rw [← bernExp_recon_eq_condOn hr, ← rawHitProb_eq_portHitProb p r i,
    ← bernExp_sub, ← bernExp_add]
  refine bernExp_congr _ fun σ => ?_
  unfold indGuard indTripleGuard
  by_cases hG : G.conn (recon hr σ) (f (pt.B i)) (f (pt.A i)) <;>
    by_cases hH : ∃ s : Fin (portEdges r i).length, σ ⟨i, s⟩ = true <;>
    simp [hG, hH]

open Classical in
/-- Per-leaf `L¹` conditional-expectation shift for `[0, 1]`-valued `φ`. -/
theorem rawCondErr_le {m : ℕ} {T V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (pt : PortTriple m T) (G : Network V E) (f : T → V)
    {p : E → ℝ} (hp : IsBias p) {r : SupLeafRec m E} (hr : LeafInv pt G f p r)
    {t : Fin m → ℝ}
    (q : (i : Fin m) → Fin ((portEdges r i).length + 1) → ℝ)
    (hq_bias : ∀ i, IsBias (q i))
    (hq_dist : ∀ i, (∑ s : Fin (portEdges r i).length,
        |p (rawSiteEdge r ⟨i, s⟩) - q i s.castSucc|) +
        q i (Fin.last (portEdges r i).length) ≤ 3 * |portHitProb p r.supList i - t i|)
    (g' : SimpleGraph ((pt.L ⊕ Fin m) ⊕ Σ i : Fin m, Fin ((portEdges r i).length + 1)))
    (hg' : g' = SimpleGraph.fromRel fun u v => match u, v with
      | .inl (.inl l₁), .inl (.inl l₂) => (leafLiftGraph pt G f r).Adj (.inl l₁) (.inl l₂)
      | .inl (.inl l), .inr s => (leafLiftGraph pt G f r).Adj (.inl l) (.inr s)
      | .inl (.inr i), .inr s => s.1 = i
      | .inr s₁, .inr s₂ => (leafLiftGraph pt G f r).Adj (.inr s₁) (.inr s₂)
      | _, _ => False)
    {φ : PortObs m pt.L → ℝ} (hφ : ∀ y, φ y ∈ Set.Icc (0 : ℝ) 1) :
    let SiteIdx' := Σ i : Fin m, Fin ((portEdges r i).length + 1)
    let obs' : (SiteIdx' → Bool) → PortObs m pt.L := fun σ =>
      (fun i => decide (∃ s : Fin ((portEdges r i).length + 1), σ ⟨i, s⟩ = true),
        (siteConn g' (Sum.elim (fun _ => true) σ)).comap Sum.inl)
    |condOn p r.ordSet (fun ω => φ (pt.obs G f ω)) r.baseVal -
        bernExp (fun u : SiteIdx' => q u.1 u.2) (fun σ => φ (obs' σ))| ≤
      bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
        (fun σ => if pt.obs G f (recon hr σ) ≠ leafBaseObs pt G f r σ then (1 : ℝ) else 0) +
      3 * ∑ i : Fin m, |portHitProb p r.supList i - t i| := by
  dsimp only
  let rawExp := bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
    (fun σ => φ (leafBaseObs pt G f r σ))
  have h1 : |condOn p r.ordSet (fun ω => φ (pt.obs G f ω)) r.baseVal - rawExp| ≤
      bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
        (fun σ => if pt.obs G f (recon hr σ) ≠ leafBaseObs pt G f r σ then (1 : ℝ) else 0) := by
    rw [← bernExp_recon_eq_condOn hr, ← bernExp_sub]
    refine abs_bernExp_le (fun _ => hp _) fun σ => ?_
    by_cases hEq : pt.obs G f (recon hr σ) = leafBaseObs pt G f r σ
    · simp [hEq]
    · rw [ite_eq_left hEq]
      have h1 := hφ (pt.obs G f (recon hr σ))
      have h2 := hφ (leafBaseObs pt G f r σ)
      exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have h2 : |rawExp - bernExp (fun u : Σ i : Fin m, Fin ((portEdges r i).length + 1) => q u.1 u.2)
      (fun σ => φ ((fun i => decide (∃ s : Fin ((portEdges r i).length + 1), σ ⟨i, s⟩ = true),
        (siteConn g' (Sum.elim (fun _ => true) σ)).comap Sum.inl)))| ≤
      3 * ∑ i : Fin m, |portHitProb p r.supList i - t i| := by
    let ψ : PortObs m pt.L → ℝ := fun y => 2 * φ y - 1
    have hψ : ∀ y, |ψ y| ≤ 1 := fun y =>
      abs_le.2 ⟨by dsimp [ψ]; linarith [(hφ y).1], by dsimp [ψ]; linarith [(hφ y).2]⟩
    have hadj := abs_rawExp_sub_adjusted_le hp hr q hq_bias hq_dist g' hg' hψ
    have hlin1 : bernExp (fun u : RawSiteIdx r => p (rawSiteEdge r u))
        (fun σ => ψ (leafBaseObs pt G f r σ)) = 2 * rawExp - 1 := by
      dsimp [ψ, rawExp]; rw [bernExp_sub, bernExp_const_mul, bernExp_const]
    let adjExp := bernExp (fun u : Σ i : Fin m, Fin ((portEdges r i).length + 1) => q u.1 u.2)
      (fun σ => φ ((fun i => decide (∃ s : Fin ((portEdges r i).length + 1), σ ⟨i, s⟩ = true),
        (siteConn g' (Sum.elim (fun _ => true) σ)).comap Sum.inl)))
    have hlin2 : bernExp (fun u : Σ i : Fin m, Fin ((portEdges r i).length + 1) => q u.1 u.2)
        (fun σ => ψ ((fun i => decide (∃ s : Fin ((portEdges r i).length + 1), σ ⟨i, s⟩ = true),
          (siteConn g' (Sum.elim (fun _ => true) σ)).comap Sum.inl))) =
        2 * adjExp - 1 := by
      dsimp [ψ, adjExp]; rw [bernExp_sub, bernExp_const_mul, bernExp_const]
    dsimp only at hadj
    have hhadj_psi : bernExp (fun u : Σ i : Fin m, Fin ((portEdges r i).length + 1) => q u.1 u.2)
        (fun σ => ψ ((fun i => @decide (∃ s : Fin ((portEdges r i).length + 1), σ ⟨i, s⟩ = true)
            inferInstance,
          (siteConn g' (Sum.elim (fun _ => true) σ)).comap Sum.inl))) =
        2 * adjExp - 1 :=
      (bernExp_congr _ fun σ => congrArg ψ (Prod.ext (funext fun i => by
        rw [decide_eq_decide]) rfl)).trans hlin2
    rw [hlin1] at hadj
    have hadj' : |(2 * rawExp - 1) - (2 * adjExp - 1)| ≤
        6 * ∑ i : Fin m, |portHitProb p r.supList i - t i| := by
      convert hadj using 3
      exact hhadj_psi.symm
    have h2eq : |(2 * rawExp - 1) - (2 * adjExp - 1)| = 2 * |rawExp - adjExp| := by
      rw [show (2 * rawExp - 1) - (2 * adjExp - 1) = 2 * (rawExp - adjExp) by ring,
        abs_mul, abs_of_pos zero_lt_two]
    linarith only [hadj', h2eq]
  calc |condOn p r.ordSet (fun ω => φ (pt.obs G f ω)) r.baseVal - _|
      = |(condOn p r.ordSet (fun ω => φ (pt.obs G f ω)) r.baseVal - rawExp) + (rawExp - _)| := by
        ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

/-- `Fin`-indexed form of `sum_supLeaves` at root weight `1`. -/
theorem sum_supLeaves_fin {m : ℕ} {E : Type*} [DecidableEq E] (p : E → ℝ)
    (F : Finset E → (E → Bool) → List (E × Fin m) → ℝ)
    (S S_ord : Finset E) (v : E → Bool) (U : List (E × Fin m)) (t : ExpTree E (Fin m)) :
    let leaves := supLeaves p S_ord v U 1 t
    ∑ z : Fin leaves.length, leaves[z].weight *
        F leaves[z].ordSet leaves[z].baseVal leaves[z].supList =
      ExpTree.supExp p (fun _ S' v' U' => F S' v' U') S S_ord v U t := by
  intro leaves
  have hlen : (leaves.map fun r => r.weight * F r.ordSet r.baseVal r.supList).length =
      leaves.length := List.length_map ..
  have hsum := sum_supLeaves p F S S_ord v U 1 t
  rw [one_mul] at hsum
  rw [← hsum, ← Fin.sum_univ_getElem]
  exact (Fintype.sum_equiv (finCongr hlen) _ _ fun z => by
    simp only [List.getElem_map, finCongr_apply]; rfl).symm

/-- Bound on `|envCov F₁ G₁ - envCov F₂ G₂|` for `[0, 1]`-valued environment functions. -/
theorem abs_envCov_sub_le {m : ℕ} {L : Type*} {t : Fin m → ℝ} (ce : ContactExperiment m L t)
    {F₁ G₁ F₂ G₂ : ce.Env → ℝ}
    (hG₁ : ∀ z, G₁ z ∈ Set.Icc (0 : ℝ) 1)
    (hF₂ : ∀ z, F₂ z ∈ Set.Icc (0 : ℝ) 1) :
    |ce.envCov F₁ G₁ - ce.envCov F₂ G₂| ≤
      2 * ce.envExp (fun z => |F₁ z - F₂ z|) + 2 * ce.envExp (fun z => |G₁ z - G₂ z|) := by
  have hmean_mem : ∀ {H : ce.Env → ℝ}, (∀ z, H z ∈ Set.Icc (0 : ℝ) 1) →
      ce.envExp H ∈ Set.Icc (0 : ℝ) 1 := fun hH =>
    ⟨ce.envExp_nonneg fun z => (hH z).1,
      (ce.envExp_mono fun z => (hH z).2).trans_eq (ce.envExp_const 1)⟩
  have h1 : |ce.envExp (fun z => F₁ z * G₁ z) - ce.envExp (fun z => F₂ z * G₂ z)| ≤
      ce.envExp (fun z => |F₁ z - F₂ z|) + ce.envExp (fun z => |G₁ z - G₂ z|) := by
    rw [← ce.envExp_sub, ← ce.envExp_add]
    refine (ce.abs_envExp_le _).trans (ce.envExp_mono fun z => ?_)
    have hid : F₁ z * G₁ z - F₂ z * G₂ z = (F₁ z - F₂ z) * G₁ z + F₂ z * (G₁ z - G₂ z) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hG₁ z).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hG₁ z).2
    · rw [abs_mul, abs_of_nonneg (hF₂ z).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hF₂ z).2
  have h2 : |ce.envExp F₁ * ce.envExp G₁ - ce.envExp F₂ * ce.envExp G₂| ≤
      ce.envExp (fun z => |F₁ z - F₂ z|) + ce.envExp (fun z => |G₁ z - G₂ z|) := by
    have hid : ce.envExp F₁ * ce.envExp G₁ - ce.envExp F₂ * ce.envExp G₂ =
        (ce.envExp F₁ - ce.envExp F₂) * ce.envExp G₁ +
          ce.envExp F₂ * (ce.envExp G₁ - ce.envExp G₂) := by ring
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hmean_mem hG₁).1, ← ce.envExp_sub]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hmean_mem hG₁).2).trans (ce.abs_envExp_le _)
    · rw [abs_mul, abs_of_nonneg (hmean_mem hF₂).1, ← ce.envExp_sub]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hmean_mem hF₂).2).trans (ce.abs_envExp_le _)
  unfold ContactExperiment.envCov
  have hsub : (ce.envExp (fun z => F₁ z * G₁ z) - ce.envExp F₁ * ce.envExp G₁) -
      (ce.envExp (fun z => F₂ z * G₂ z) - ce.envExp F₂ * ce.envExp G₂) =
      (ce.envExp (fun z => F₁ z * G₁ z) - ce.envExp (fun z => F₂ z * G₂ z)) -
        (ce.envExp F₁ * ce.envExp G₁ - ce.envExp F₂ * ce.envExp G₂) := by ring
  rw [hsub]
  exact (abs_sub _ _).trans (by linarith)

end Percolation.SiteTrigger
