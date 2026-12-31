/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.WeakRows.Defs

/-!
# Conditional independence under a screen permission

See `GUIDE.md` §10. The screen constraints and the requested weak states are coordinate
restrictions of the same parallel-stage product. Inserting a new weak restriction changes
one factor only, so the joint conditional probability is the product of the marginals.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- Oppositely monotone events are negatively correlated under a product law. -/
theorem bernProb_inter_le_mul_of_isLowerSet_isUpperSet {ι : Type*} [Fintype ι]
    [DecidableEq ι] {p : ι → ℝ} (hp : IsBias p) {A B : Set (ι → Bool)}
    (hA : IsLowerSet A) (hB : IsUpperSet B) :
    bernProb p (A ∩ B) ≤ bernProb p A * bernProb p B := by
  have h := bernCov_nonpos hp hB.monotone_indicator_one hA.antitone_indicator_one
  rw [bernCov_indicator_one, Set.inter_comm, mul_comm] at h
  exact sub_nonpos.mp h

/-- Closing edges preserves a break and all the forbidden hits. -/
theorem isLowerSet_stagePerm (S : SerialStage (Fin 6)) (side : Bool) (T : Finset (Fin 2)) :
    IsLowerSet {ω | stagePerm S side T ω} := by
  intro ω ω' hle h
  refine ⟨S.isLowerSet_breakEvent hle h.1, fun sc => ?_⟩
  have hsc := h.2 sc
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsc ⊢ <;>
    exact ⟨mt (S.isUpperSet_hitEvent _ _ hle) hsc.1,
      fun hT => mt (S.isUpperSet_hitEvent _ _ hle) (hsc.2 hT)⟩

/-- With empty permission both screens must miss. -/
theorem stagePerm_empty_iff (S : SerialStage (Fin 6)) (side : Bool)
    (ω : Fin S.numEdges → Bool) :
    stagePerm S side ∅ ω ↔ ω ∈ S.breakEvent ∧ ∀ sc, ¬S.hitsEnd (screenProbe sc) ω := by
  cases side <;> simp [stagePerm, SerialStage.hitsEnd, not_or, and_comm]

/-- The all-miss event satisfies every permission and has no weak hit. -/
theorem breakNoHitsProb_le_stagePerm_noWeak (S : SerialStage (Fin 6)) (side : Bool)
    (T : Finset (Fin 2)) :
    S.breakNoHitsProb ≤ bernProb S.bias {ω | stagePerm S side T ω ∧
      ∀ i : Fin 4, ¬S.hitsEnd (weakProbe i) ω} := by
  refine bernProb_mono S.isBias fun ω ⟨hbrk, hno⟩ => ⟨⟨hbrk, fun sc => ?_⟩, fun i => hno _⟩
  obtain ⟨hl, hr⟩ := not_or.mp (hno (screenProbe sc))
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, hl, hr, not_false_eq_true,
    implies_true, and_self]

/-- Positive all-miss mass makes every permission a valid conditioning event. -/
theorem stagePerm_pos {S : SerialStage (Fin 6)} (hs : 0 < S.breakNoHitsProb) (side : Bool)
    (T : Finset (Fin 2)) : 0 < bernProb S.bias {ω | stagePerm S side T ω} :=
  hs.trans_le ((breakNoHitsProb_le_stagePerm_noWeak S side T).trans
    (bernProb_mono S.isBias fun _ h => h.1))

/-- A probe outside the incident vertices cannot reach either end of the stage. -/
theorem stage_not_hitsEnd_of_not_mem (S : SerialStage (Fin 6)) (p : Fin 6)
    (hnot : ∀ e, Sum.inr (Sum.inl p) ∉ S.net.members e) (ω : Fin S.numEdges → Bool) :
    ω ∉ S.hitEvent false p ∧ ω ∉ S.hitEvent true p ∧ ¬S.hitsEnd p ω := by
  have hn (b : Bool) : ω ∉ S.hitEvent b p := fun h => by
    cases isolated_of_no_incident_edges S.net ω hnot h
  exact ⟨hn false, hn true, not_or.mpr ⟨hn false, hn true⟩⟩

/-- Exchange the two oriented coordinates in a conditional covariance. -/
theorem localOrientCov_comm (C : SerialChain (Fin 6)) (h : ℝ) (s : Fin C.len)
    (i j : Fin 4) (u v : Bool) :
    localOrientCov C h s i j u v = localOrientCov C h s j i v u := by
  dsimp only [localOrientCov]
  rw [mul_comm (localOrientRate C h s i u * h)]
  congr 4
  ext ω
  exact and_congr_right fun _ => and_congr_right fun _ => and_comm

section Parallel

variable (S : SerialStage (Fin 6)) (hP : S.IsParallel) (hs : 0 < S.breakNoHitsProb)
  (side : Bool) (T : Finset (Fin 2))

include hP hs in
/-- Arbitrary weak state restrictions factor given a permission in a parallel stage. -/
theorem perm_state_product (F : Fin 4 → Option Bool → Prop) :
    ∀ B : Finset (Fin 4),
      let P := bernProb S.bias {ω | stagePerm S side T ω}
      bernProb S.bias {ω | stagePerm S side T ω ∧ ∀ i ∈ B, F i (S.probeState ω (weakProbe i))} / P =
        ∏ i ∈ B, bernProb S.bias {ω | stagePerm S side T ω ∧
          F i (S.probeState ω (weakProbe i))} / P := by
  classical
  let scr (sc : Fin 2) (o : Option Bool) :=
    if side then o ≠ some false ∧ (sc ∉ T → o ≠ some true)
    else o ≠ some true ∧ (sc ∉ T → o ≠ some false)
  let pred (B : Finset (Fin 4)) (p : Fin 6) (o : Option Bool) :=
    (∀ sc, p = screenProbe sc → scr sc o) ∧ (∀ i ∈ B, p = weakProbe i → F i o)
  let q (B : Finset (Fin 4)) (p : Fin 6) :=
    ∑ o, if pred B p o then S.stateWeight p o else 0
  let W (B : Finset (Fin 4)) := bernProb S.bias {ω | stagePerm S side T ω ∧
    ∀ i ∈ B, F i (S.probeState ω (weakProbe i))}
  have hw (B) : W B = S.breakNoHitsProb * ∏ p, q B p := by
    refine Eq.trans ?_ (hP.bernProb_forall_probeState hs (pred B))
    apply congrArg (bernProb S.bias)
    ext ω
    simp only [Set.mem_ofPred_eq, stagePerm, and_assoc]
    refine and_congr_right fun hb => ?_
    simp only [pred, forall_and, scr, ne_eq, S.probeState_eq_some hb]
    exact ⟨fun ⟨ha, hf⟩ => ⟨fun _ sc he => he.symm ▸ ha sc,
      fun _ i hi he => he.symm ▸ hf i hi⟩,
      fun ⟨ha, hf⟩ => ⟨fun sc => ha _ sc rfl, fun i hi => hf _ i hi rfl⟩⟩
  have hstep (i) (B : Finset (Fin 4)) (hi : i ∉ B) :
      W (insert i B) * W ∅ = W {i} * W B := by
    simp only [hw, mul_mul_mul_comm S.breakNoHitsProb _ S.breakNoHitsProb, ← prod_mul_distrib]
    apply congrArg (S.breakNoHitsProb * S.breakNoHitsProb * ·)
    refine prod_congr rfl fun p _ => ?_
    have hsame (A D : Finset (Fin 4))
        (he : ∀ k, p = weakProbe k → (k ∈ A ↔ k ∈ D)) : q A p = q D p := by
      refine sum_congr rfl fun o _ => ?_
      have heq : pred A p o ↔ pred D p o := and_congr_right fun _ =>
        ⟨fun ha k hk e => ha k ((he k e).mpr hk) e,
          fun hd k hk e => hd k ((he k e).mp hk) e⟩
      exact if_congr heq rfl rfl
    by_cases hp : p = weakProbe i
    · have he (k) (e : p = weakProbe k) := weakProbe_injective (e.symm.trans hp)
      rw [hsame (insert i B) {i} (fun k e => by simp [he k e]),
        hsame ∅ B (fun k e => by simp [he k e, hi])]
    · have he (k) (e : p = weakProbe k) : k ≠ i := fun h => hp (h ▸ e)
      rw [hsame (insert i B) B (fun k e => by simp [he k e]),
        hsame {i} ∅ (fun k e => by simp [he k e]), mul_comm]
  let P := bernProb S.bias {ω | stagePerm S side T ω}
  have hp : P ≠ 0 := (stagePerm_pos hs side T).ne'
  have he : W ∅ = P := by simp [W, P]
  intro B
  dsimp only
  induction B using Finset.induction_on with
  | empty => simpa only [W, prod_empty, notMem_empty, false_implies, implies_true, and_true]
      using div_self hp
  | insert i B hi ih =>
    rw [prod_insert hi, ← ih]
    have hi' : W {i} = bernProb S.bias {ω | stagePerm S side T ω ∧
        F i (S.probeState ω (weakProbe i))} := by simp [W]
    change W (insert i B) / P = _ / P * (W B / P)
    rw [← hi', div_mul_div_comm, ← hstep i B hi, he, mul_div_mul_right _ _ hp]

include hP hs in
/-- Under a screen permission the left, right and unoriented hits of distinct weak
probes factor on parallel stages. -/
theorem isParallel_stagePerm_weak_indep (L R E : Finset (Fin 4)) (hLR : Disjoint L R)
    (hLE : Disjoint L E) (hRE : Disjoint R E) :
    let P := bernProb S.bias {ω | stagePerm S side T ω}
    bernProb S.bias {ω | stagePerm S side T ω ∧
        (∀ i ∈ L, ω ∈ S.hitEvent false (weakProbe i)) ∧
        (∀ i ∈ R, ω ∈ S.hitEvent true (weakProbe i)) ∧
        (∀ i ∈ E, S.hitsEnd (weakProbe i) ω)} / P =
      (∏ i ∈ L, bernProb S.bias {ω |
        stagePerm S side T ω ∧ ω ∈ S.hitEvent false (weakProbe i)} / P) *
      (∏ j ∈ R, bernProb S.bias {ω |
        stagePerm S side T ω ∧ ω ∈ S.hitEvent true (weakProbe j)} / P) *
      (∏ k ∈ E, bernProb S.bias {ω | stagePerm S side T ω ∧ S.hitsEnd (weakProbe k) ω} / P) := by
  let F (i : Fin 4) (o : Option Bool) :=
    (i ∈ L → o = some false) ∧ (i ∈ R → o = some true) ∧ (i ∈ E → o ≠ none)
  have h := perm_state_product S hP hs side T F (L ∪ R ∪ E)
  dsimp only at h ⊢
  rw [prod_union (disjoint_union_left.mpr ⟨hLE, hRE⟩), prod_union hLR] at h
  refine Eq.trans ?_ (h.trans ?_)
  · congr 2
    ext ω
    refine and_congr_right fun hp => ?_
    simp only [F, ne_eq, S.probeState_eq_some hp.1, S.probeState_eq_none, not_not]
    exact ⟨fun ⟨hl, hr, he⟩ i _ => ⟨hl i, hr i, he i⟩, fun hf =>
      ⟨fun i hi => (hf i (mem_union_left _ (mem_union_left _ hi))).1 hi,
        fun i hi => (hf i (mem_union_left _ (mem_union_right _ hi))).2.1 hi,
        fun i hi => (hf i (mem_union_right _ hi)).2.2 hi⟩⟩
  · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
    · refine prod_congr rfl fun i hi => ?_
      congr 2
      ext ω
      refine and_congr_right fun hp => ?_
      simp [F, hi, disjoint_left.mp hLR hi, disjoint_left.mp hLE hi, S.probeState_eq_some hp.1]
    · refine prod_congr rfl fun i hi => ?_
      congr 2
      ext ω
      refine and_congr_right fun hp => ?_
      simp [F, hi, disjoint_right.mp hLR hi, disjoint_left.mp hRE hi, S.probeState_eq_some hp.1]
    · refine prod_congr rfl fun i hi => ?_
      congr 2
      ext ω
      refine and_congr_right fun _ => ?_
      simp [F, hi, disjoint_right.mp hLE hi, disjoint_right.mp hRE hi]

end Parallel

/-- The two signed weak hit indicators have zero conditional covariance on a parallel stage. -/
theorem isParallel_localOrientCov_eq_zero (C : SerialChain (Fin 6)) (h : ℝ)
    (s : Fin C.len) (hP : (C.stages s).IsParallel) (hs : 0 < (C.stages s).breakNoHitsProb)
    {i j : Fin 4} (hij : i ≠ j) (u v : Bool) :
    localOrientCov C h s i j u v = 0 := by
  classical
  by_cases hh : h = 0
  · simp [localOrientCov, hh]
  let S := C.stages s
  let F (k : Fin 4) (o : Option Bool) := o = some (if k = i then u else v)
  have hind := perm_state_product S hP hs false ∅ F {i, j}
  simp only [prod_pair hij, forall_mem_insert, mem_singleton, forall_eq, F, ↓reduceIte,
    hij.symm, stagePerm_empty_iff, and_assoc] at hind
  have hstate (k : Fin 4) (b : Bool) (ω) (hb : ω ∈ S.breakEvent) :=
    S.probeState_eq_some hb (weakProbe k) b
  have hset (k : Fin 4) (b : Bool) :
      {ω | ω ∈ S.breakEvent ∧ (∀ sc, ¬S.hitsEnd (screenProbe sc) ω) ∧
        S.probeState ω (weakProbe k) = some b} =
      {ω | ω ∈ S.breakEvent ∧ (∀ sc, ¬S.hitsEnd (screenProbe sc) ω) ∧
        ω ∈ S.hitEvent b (weakProbe k)} := by
    ext ω
    exact and_congr_right fun hb => and_congr_right fun _ => hstate k b ω hb
  have hjoint : {ω | ω ∈ S.breakEvent ∧ (∀ sc, ¬S.hitsEnd (screenProbe sc) ω) ∧
        S.probeState ω (weakProbe i) = some u ∧ S.probeState ω (weakProbe j) = some v} =
      {ω | ω ∈ S.breakEvent ∧ (∀ sc, ¬S.hitsEnd (screenProbe sc) ω) ∧
        ω ∈ S.hitEvent u (weakProbe i) ∧ ω ∈ S.hitEvent v (weakProbe j)} := by
    ext ω
    exact and_congr_right fun hb => and_congr_right fun _ =>
      and_congr (hstate i u ω hb) (hstate j v ω hb)
  rw [hjoint, hset, hset] at hind
  cases u <;> cases v <;>
    simp only [localOrientCov, localOrientRate, breakNoScreensProb, Bool.false_eq_true,
      ↓reduceIte, div_mul_eq_div_div, div_mul_cancel₀ _ hh, S] at hind ⊢ <;>
    rw [hind, sub_self, zero_div]

end Percolation.BondChain
