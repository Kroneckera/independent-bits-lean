/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Site.SmallDefinable.PairSupport
public import Percolation.Undecidability.Compactness.Face.Approximation

/-!
# Trigger deletion and separation

See `GUIDE.md` §10. An edge containing both terminals of a port forces its guard. Bound the cost
of removing edges that force several guards, and separate ports by a shortest open chain
argument.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SmallDefinable

/-- A hyperedge `e` is a *trigger* of port `i` if it contains both `t (i, false)` and `t (i, true)`.
-/
def IsTrigger {m : ℕ} {V E : Type*} (G : Network V E) (t : Fin m × Bool → V)
    (i : Fin m) (e : E) : Prop :=
  t (i, false) ∈ G.members e ∧ t (i, true) ∈ G.members e

/-- A hyperedge `e` is a *common trigger* if it is a trigger of two distinct ports `i ≠ j`. -/
def IsCommonTrigger {m : ℕ} {V E : Type*} (G : Network V E)
    (t : Fin m × Bool → V) (e : E) : Prop :=
  ∃ i j : Fin m, i ≠ j ∧ IsTrigger G t i e ∧ IsTrigger G t j e

/-- Under full support and the pair-support zero face, every configuration satisfies the pair
support rule. -/
lemma termPartition_notMem_forbidden_of_fullSupport {m : ℕ} {V E : Type*}
    [Fintype E] [DecidableEq E] {G : Network V E} {t : Fin m × Bool → V} {p : E → ℝ}
    (hp : FullSupport p) (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m))
    (ω : E → Bool) : G.termPartition t ω ∉ pairSupportForbidden m := by
  intro hforb
  have h0 : G.termLaw t p (G.termPartition t ω) = 0 := hsupp _ hforb
  have hpos : 0 < G.termLaw t p (G.termPartition t ω) :=
    bernProb_pos_of_mem hp.isBias rfl (bernWeight_pos hp ω)
  linarith

/-- Two distinct terminals are disconnected with positive probability under full support. -/
theorem guardProb_lt_one {T V E : Type*} [Fintype E] [DecidableEq E]
    (G : Network V E) {t : T → V} (ht : t.Injective) {p : E → ℝ} (hp : FullSupport p)
    {u v : T} (hne : u ≠ v) : bernProb p {ω | G.conn ω (t u) (t v)} < 1 := by
  have hmem : (fun _ : E => false) ∈ {ω | G.conn ω (t u) (t v)}ᶜ := by
    change ¬G.conn (fun _ => false) (t u) (t v)
    rw [Network.conn_false]
    exact ht.ne hne
  have hpos := bernProb_pos_of_closed_mem hp.isBias (fun e => (hp e).2) hmem
  rw [bernProb_compl] at hpos
  exact sub_pos.1 hpos

private lemma shared_hit_covariance {b x y z : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ 1 - b)
    (hx : 0 ≤ 1 - x) (hy : 0 ≤ 1 - y) (hxy : x * y ≤ z) :
    b * ((1 - (b + (1 - b) * x)) * (1 - (b + (1 - b) * y))) ≤
      b + (1 - b) * z - (b + (1 - b) * x) * (b + (1 - b) * y) := by
  have hsq : (1 - b) ^ 2 ≤ 1 - b := by
    rw [sq]
    exact mul_le_of_le_one_right hb' (sub_le_self _ hb)
  calc
    _ = (1 - b) ^ 2 * (b * ((1 - x) * (1 - y))) := by ring
    _ ≤ (1 - b) * (b * ((1 - x) * (1 - y))) :=
      mul_le_mul_of_nonneg_right hsq (mul_nonneg hb (mul_nonneg hx hy))
    _ = b + (1 - b) * (x * y) - (b + (1 - b) * x) * (b + (1 - b) * y) := by ring
    _ ≤ _ := sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy hb')) le_rfl

/-- For any two ports `i, j`, the probability of an open common trigger of `i` and `j` is bounded
above by `Cov(G_i, G_j) / ((1 - g_i) (1 - g_j))`. -/
private lemma bernProb_commonTrigger_pair_le {m : ℕ} {V E : Type*} [Fintype E] [DecidableEq E]
    (G : Network V E) (t : Fin m × Bool → V) (ht : t.Injective)
    {p : E → ℝ} (hp : FullSupport p) (i j : Fin m) :
    bernProb p {ω | ∃ e, IsTrigger G t i e ∧ IsTrigger G t j e ∧ ω e = true} ≤
      (lawProb (G.termLaw t p) {π | π (i, false) (i, true) ∧ π (j, false) (j, true)} -
        connProb (G.termLaw t p) (i, false) (i, true) *
          connProb (G.termLaw t p) (j, false) (j, true)) /
      ((1 - connProb (G.termLaw t p) (i, false) (i, true)) *
        (1 - connProb (G.termLaw t p) (j, false) (j, true))) := by
  classical
  let S : Finset E := univ.filter fun e => IsTrigger G t i e ∧ IsTrigger G t j e
  let Ai : Set (E → Bool) := {ω | G.conn ω (t (i, false)) (t (i, true))}
  let Aj : Set (E → Bool) := {ω | G.conn ω (t (j, false)) (t (j, true))}
  let Eon : Set (E → Bool) := {ω | ∃ e ∈ S, ω e = true}
  let Eoff : Set (E → Bool) := {ω | ∀ e ∈ S, ω e = false}
  have hEon_eq : {ω : E → Bool | ∃ e, IsTrigger G t i e ∧ IsTrigger G t j e ∧ ω e = true} =
      Eon := by
    ext ω; simp [Eon, S, and_assoc]
  have hEoff_eq : Eoff = Eonᶜ := by
    ext ω
    simp only [Eoff, Eon, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
    exact forall₂_congr fun e _ => by cases ω e <;> simp
  rw [hEon_eq, lawProb_termLaw, connProb_termLaw, connProb_termLaw]
  change bernProb p Eon ≤
    (bernProb p (Ai ∩ Aj) - bernProb p Ai * bernProb p Aj) /
      ((1 - bernProb p Ai) * (1 - bernProb p Aj))
  set b := bernProb p Eon
  have h1mb_eq : 1 - b = ∏ e ∈ S, (1 - p e) := by
    rw [← bernProb_compl p Eon, ← hEoff_eq, bernProb_forall_mem_false]
  have h1mb_pos : 0 < 1 - b := h1mb_eq ▸ prod_pos fun e _ => sub_pos.2 (hp e).2
  have hb_nn : 0 ≤ b := bernProb_nonneg hp.isBias Eon
  have hEon_Ai : Eon ⊆ Ai := fun ω ⟨e, heS, heo⟩ =>
    Network.conn_of_mem_members heo (mem_filter.1 heS).2.1.1 (mem_filter.1 heS).2.1.2
  have hEon_Aj : Eon ⊆ Aj := fun ω ⟨e, heS, heo⟩ =>
    Network.conn_of_mem_members heo (mem_filter.1 heS).2.2.1 (mem_filter.1 heS).2.2.2
  let p₀ : E → ℝ := fun e => if e ∈ S then 0 else p e
  have hp₀ : IsBias p₀ := fun e => by
    dsimp only [p₀]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨(hp e).1.le, (hp e).2.le⟩
  have hwt_off : ∀ ω, ω ∈ Eoff → bernWeight p ω = (1 - b) * bernWeight p₀ ω := fun ω hω => by
    rw [h1mb_eq, bernWeight, bernWeight,
      ← prod_mul_prod_compl S (fun e => if ω e then p e else 1 - p e),
      ← prod_mul_prod_compl S (fun e => if ω e then p₀ e else 1 - p₀ e)]
    have hS1 : ∏ e ∈ S, (if ω e then p e else 1 - p e) = ∏ e ∈ S, (1 - p e) :=
      prod_congr rfl fun e he => by simp [hω e he]
    have hS0 : ∏ e ∈ S, (if ω e then p₀ e else 1 - p₀ e) = 1 :=
      prod_eq_one fun e he => by simp [p₀, he, hω e he]
    have hSc : ∏ e ∈ Sᶜ, (if ω e then p₀ e else 1 - p₀ e) =
        ∏ e ∈ Sᶜ, (if ω e then p e else 1 - p e) :=
      prod_congr rfl fun e he => by simp [p₀, mem_compl.1 he]
    rw [hS1, hS0, one_mul, hSc]
  have hwt_on : ∀ ω, ω ∉ Eoff → bernWeight p₀ ω = 0 := fun ω hω => by
    have hex : ∃ e ∈ S, ω e = true := by rw [hEoff_eq] at hω; exact not_not.1 hω
    obtain ⟨e, heS, heo⟩ := hex
    exact prod_eq_zero (mem_univ e) (by simp [p₀, heS, heo])
  have hsplit : ∀ X : Set (E → Bool), Eon ⊆ X → bernProb p X = b + (1 - b) * bernProb p₀ X := by
    intro X hX
    have h1 := bernProb_inter_add_bernProb_diff p X Eon
    have h2 : X ∩ Eon = Eon := Set.inter_eq_right.2 hX
    have h3 : X \ Eon = X ∩ Eoff := by rw [Set.sdiff_eq, hEoff_eq]
    have hcond : bernProb p (X ∩ Eoff) = (1 - b) * bernProb p₀ X := by
      rw [bernProb_def, bernProb_def, bernExp, bernExp, mul_sum]
      refine sum_congr rfl fun ω _ => ?_
      by_cases hω : ω ∈ Eoff
      · rw [hwt_off ω hω, mul_assoc]
        congr 1
        by_cases hXω : ω ∈ X <;> simp [hXω, hω]
      · rw [hwt_on ω hω, zero_mul, mul_zero,
          Set.indicator_of_notMem (fun (h : ω ∈ X ∩ Eoff) => hω h.2), mul_zero]
    rw [h2, h3, hcond] at h1
    exact h1.symm
  have hlt1 (k : Fin m) : bernProb p {ω | G.conn ω (t (k, false)) (t (k, true))} < 1 :=
    guardProb_lt_one G ht hp (by simp)
  have hden_pos : 0 < (1 - bernProb p Ai) * (1 - bernProb p Aj) :=
    mul_pos (sub_pos.2 (hlt1 i)) (sub_pos.2 (hlt1 j))
  rw [le_div_iff₀ hden_pos]
  set qi := bernProb p₀ Ai
  set qj := bernProb p₀ Aj
  set qij := bernProb p₀ (Ai ∩ Aj)
  have hgi : bernProb p Ai = b + (1 - b) * qi := hsplit Ai hEon_Ai
  have hgj : bernProb p Aj = b + (1 - b) * qj := hsplit Aj hEon_Aj
  have hgij : bernProb p (Ai ∩ Aj) = b + (1 - b) * qij :=
    hsplit (Ai ∩ Aj) (Set.subset_inter hEon_Ai hEon_Aj)
  have hq_harris : qi * qj ≤ qij :=
    bernProb_mul_le_bernProb_inter hp₀ (G.isUpperSet_setOf_conn _ _) (G.isUpperSet_setOf_conn _ _)
  have h1qi : 0 ≤ 1 - qi := sub_nonneg.2 (bernProb_le_one hp₀ Ai)
  have h1qj : 0 ≤ 1 - qj := sub_nonneg.2 (bernProb_le_one hp₀ Aj)
  rw [hgi, hgj, hgij]
  exact shared_hit_covariance hb_nn h1mb_pos.le h1qi h1qj hq_harris

/-- **Deleting common triggers.**
In a strictly interior network `(G, p)` obeying the pair support rule, setting `p' e = 0` on all
common triggers (and dropping them) yields a strictly interior network `(G', p')` with no common
triggers, still obeying `zeroFace (pairSupportForbidden m)`, whose terminal law differs from
`G.termLaw t p` in `ℓ¹` by at most `2 * ∑_{i < j} cov(G_i, G_j) / ((1 - g_i)(1 - g_j))` (assuming
each guard mean `g_i < 1`). -/
theorem delete_common_triggers {m : ℕ} {V E : Type}
    [Fintype E] [DecidableEq E] (G : Network V E) (t : Fin m × Bool → V) (ht : t.Injective)
    {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m)) :
    ∃ (E' : Type) (_ : Fintype E') (_ : DecidableEq E') (G' : Network V E') (p' : E' → ℝ),
      (∀ e, 0 < p' e ∧ p' e < 1) ∧
      (∀ e, ¬IsCommonTrigger G' t e) ∧
      G'.termLaw t p' ∈ zeroFace (pairSupportForbidden m) ∧
      ∑ π, |G'.termLaw t p' π - G.termLaw t p π| ≤
        2 * ∑ i : Fin m, ∑ j : Fin m with i < j,
          (lawProb (G.termLaw t p) {π | π (i, false) (i, true) ∧ π (j, false) (j, true)} -
            connProb (G.termLaw t p) (i, false) (i, true) *
              connProb (G.termLaw t p) (j, false) (j, true)) /
          ((1 - connProb (G.termLaw t p) (i, false) (i, true)) *
            (1 - connProb (G.termLaw t p) (j, false) (j, true))) := by
  classical
  have hp_fs : FullSupport p := hp
  let E' := {e : E // ¬IsCommonTrigger G t e}
  let G' : Network V E' := G.comp Subtype.val
  let p' : E' → ℝ := fun e => p e.val
  let del : (E → Bool) → (E → Bool) := fun ω e => if IsCommonTrigger G t e then false else ω e
  have hconn_del : ∀ ω : E → Bool, G'.conn (ω ∘ Subtype.val) = G.conn (del ω) := fun ω => by
    refine Network.conn_congr fun x y => ⟨?_, ?_⟩
    · rintro ⟨⟨e, hne⟩, he, hx, hy⟩
      exact ⟨e, by dsimp only [del]; rw [ite_eq_right hne]; exact he, hx, hy⟩
    · rintro ⟨e, he, hx, hy⟩
      by_cases hct : IsCommonTrigger G t e
      · dsimp only [del] at he; rw [ite_eq_left hct] at he; exact absurd he Bool.false_ne_true
      · exact ⟨⟨e, hct⟩, by simpa [del, hct] using he, hx, hy⟩
  have hlaw_del : ∀ π, G'.termLaw t p' π = bernProb p {ω | G.termPartition t (del ω) = π} := by
    intro π
    rw [Network.termLaw_apply]
    have hcomp := bernProb_comp_embedding
      (Function.Embedding.subtype fun e : E => ¬IsCommonTrigger G t e)
      p {ω' | G'.termPartition t ω' = π}
    change bernProb p {ω | G'.termPartition t (ω ∘ Subtype.val) = π} =
      bernProb p' {ω' | G'.termPartition t ω' = π} at hcomp
    rw [← hcomp]
    refine congrArg (bernProb p) (Set.ext fun ω => ?_)
    simp only [Set.mem_ofPred_eq, Network.termPartition, hconn_del ω]
  have hsupp' : G'.termLaw t p' ∈ zeroFace (pairSupportForbidden m) := by
    intro π hπ
    rw [hlaw_del π]
    have hempty : {ω : E → Bool | G.termPartition t (del ω) = π} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω =>
        termPartition_notMem_forbidden_of_fullSupport hp_fs hsupp (del ω) (hω.symm ▸ hπ)
    rw [hempty, bernProb_empty]
  refine ⟨E', inferInstance, inferInstance, G', p', fun e => hp e.val, fun e => e.property,
    hsupp', ?_⟩
  have hcoup : ∑ π, |G'.termLaw t p' π - G.termLaw t p π| ≤
      2 * bernProb p {ω | G.termPartition t (del ω) ≠ G.termPartition t ω} := by
    simp_rw [hlaw_del, Network.termLaw_apply]
    exact sum_abs_bernProb_sub_le hp_fs.isBias (fun ω => G.termPartition t (del ω))
      (G.termPartition t)
  have hsub : {ω : E → Bool | G.termPartition t (del ω) ≠ G.termPartition t ω} ⊆
      ⋃ i : Fin m, ⋃ j ∈ univ.filter (fun j => i < j),
        {ω | ∃ e, IsTrigger G t i e ∧ IsTrigger G t j e ∧ ω e = true} := by
    intro ω hne
    have hω_ne : del ω ≠ ω := fun h => hne (congrArg (G.termPartition t) h)
    obtain ⟨e, he⟩ := not_forall.1 (mt funext hω_ne)
    have hct : IsCommonTrigger G t e := by
      by_contra h
      exact he (by simp [del, h])
    have heo : ω e = true := by
      cases hval : ω e
      · dsimp only [del] at he; rw [ite_eq_left hct] at he; exact absurd hval.symm he
      · rfl
    obtain ⟨i, j, hij, hti, htj⟩ := hct
    rw [Set.mem_iUnion]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, Set.mem_biUnion (mem_filter.2 ⟨mem_univ j, hlt⟩) ⟨e, hti, htj, heo⟩⟩
    · exact ⟨j, Set.mem_biUnion (mem_filter.2 ⟨mem_univ i, hgt⟩) ⟨e, htj, hti, heo⟩⟩
  have hub : bernProb p {ω | G.termPartition t (del ω) ≠ G.termPartition t ω} ≤
      ∑ i : Fin m, ∑ j : Fin m with i < j,
        bernProb p {ω | ∃ e, IsTrigger G t i e ∧ IsTrigger G t j e ∧ ω e = true} := by
    refine (bernProb_mono hp_fs.isBias hsub).trans ((bernProb_iUnion_le hp_fs.isBias _).trans ?_)
    exact sum_le_sum fun i _ => bernProb_biUnion_le hp_fs.isBias _ _
  have hbound : ∑ i : Fin m, ∑ j : Fin m with i < j,
        bernProb p {ω | ∃ e, IsTrigger G t i e ∧ IsTrigger G t j e ∧ ω e = true} ≤
      ∑ i : Fin m, ∑ j : Fin m with i < j,
        (lawProb (G.termLaw t p) {π | π (i, false) (i, true) ∧ π (j, false) (j, true)} -
          connProb (G.termLaw t p) (i, false) (i, true) *
            connProb (G.termLaw t p) (j, false) (j, true)) /
        ((1 - connProb (G.termLaw t p) (i, false) (i, true)) *
          (1 - connProb (G.termLaw t p) (j, false) (j, true))) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => bernProb_commonTrigger_pair_le G t ht hp_fs i j
  exact hcoup.trans (mul_le_mul_of_nonneg_left (hub.trans hbound) zero_le_two)

/-- A chain of hyperedges `es` connecting `u` to `v` in `G`. -/
private def IsEdgeChain {V E : Type*} (G : Network V E) : List E → V → V → Prop
  | [], u, v => u = v
  | e :: es, u, v => ∃ w, u ∈ G.members e ∧ w ∈ G.members e ∧ IsEdgeChain G es w v

/-- Any connection in `G.conn ω` is witnessed by a chain of open hyperedges. -/
private lemma exists_isEdgeChain_of_conn {V E : Type*} {G : Network V E} {ω : E → Bool}
    {u v : V} (h : G.conn ω u v) :
    ∃ es : List E, (∀ e ∈ es, ω e = true) ∧ IsEdgeChain G es u v := by
  rw [Network.conn_iff_reflTransGen] at h
  refine Relation.ReflTransGen.head_induction_on h ⟨[], by simp, rfl⟩ ?_
  rintro a b ⟨e, he, ha, hb⟩ _ ⟨es, hes, hch⟩
  refine ⟨e :: es, fun f hf => (List.mem_cons.1 hf).elim (fun h => h ▸ he) (hes f), b, ha, hb, hch⟩

/-- Opening the hyperedges of a chain connects its endpoints. -/
private lemma conn_of_isEdgeChain {V E : Type*} [DecidableEq E] {G : Network V E}
    {es : List E} {u v : V} (h : IsEdgeChain G es u v) :
    G.conn (fun e => decide (e ∈ es)) u v := by
  induction es generalizing u with
  | nil => rw [h]
  | cons e es ih =>
    obtain ⟨w, hu, hw, hch⟩ := h
    have h1 : G.conn (fun f => decide (f ∈ e :: es)) u w :=
      Network.conn_of_mem_members (by simp) hu hw
    have h2 : G.conn (fun f => decide (f ∈ e :: es)) w v :=
      G.conn_mono (fun f => by by_cases hf : f ∈ es <;> simp [hf]) (ih hch)
    exact (G.conn _).trans' h1 h2

/-- A connection between distinct vertices uses an open hyperedge containing the starting vertex.
-/
private lemma exists_mem_of_conn_ne {V E : Type*} {G : Network V E} {ω : E → Bool}
    {u v : V} (h : G.conn ω u v) (hne : u ≠ v) :
    ∃ e, ω e = true ∧ u ∈ G.members e := by
  rw [Network.conn_iff_reflTransGen] at h
  refine Relation.ReflTransGen.head_induction_on h (fun hne => absurd rfl hne) ?_ hne
  rintro a _ ⟨e, he, ha, _⟩ _ _ _
  exact ⟨e, he, ha⟩

/-- A suffix of an edge chain starting at any vertex `x` belonging to an edge `e ∈ es`. -/
private lemma exists_suffix_isEdgeChain {V E : Type*} {G : Network V E}
    {es : List E} {u v x : V} {e : E} (hch : IsEdgeChain G es u v)
    (he : e ∈ es) (hx : x ∈ G.members e) :
    ∃ es' : List E, es'.length ≤ es.length ∧ (∀ f ∈ es', f ∈ es) ∧ IsEdgeChain G es' x v := by
  induction es generalizing u with
  | nil => simp at he
  | cons e₁ rest ih =>
    obtain ⟨w, _, hw, hrest⟩ := hch
    rcases List.mem_cons.1 he with rfl | hmem
    · exact ⟨e :: rest, le_rfl, fun _ hf => hf, w, hx, hw, hrest⟩
    · obtain ⟨es', hlen, hsub, hch'⟩ := ih hrest hmem
      exact ⟨es', Nat.le_succ_of_le hlen, fun f hf => List.mem_cons_of_mem _ (hsub f hf), hch'⟩

/-- **Shortest-chain separation without triggers.**
In a strictly interior network `(G, p)` obeying the pair support rule,
opening all edges that are not triggers of port `i` cannot connect `{t (i, false), t (i, true)}` to
any terminal `t (j, b)` of another port `j ≠ i`. -/
theorem not_conn_of_no_triggers {m : ℕ} {V E : Type*}
    [Fintype E] [DecidableEq E] (G : Network V E) (t : Fin m × Bool → V) (ht : t.Injective)
    {p : E → ℝ} (hp : ∀ e, 0 < p e ∧ p e < 1)
    (hsupp : G.termLaw t p ∈ zeroFace (pairSupportForbidden m))
    (i j : Fin m) (hij : i ≠ j) (b₁ b₂ : Bool) :
    letI := Classical.dec
    ¬G.conn (fun e => decide (¬IsTrigger G t i e)) (t (i, b₁)) (t (j, b₂)) := by
  intro hconn
  obtain ⟨es₀, hes₀_nt, hch₀⟩ := exists_isEdgeChain_of_conn hconn
  have hes₀ : ∀ e ∈ es₀, ¬IsTrigger G t i e := fun e he =>
    @of_decide_eq_true _ (Classical.dec _) (hes₀_nt e he)
  suffices ∀ (n : ℕ) (es : List E) (b : Bool) (j' : Fin m) (b' : Bool),
      es.length = n → j' ≠ i → (∀ e ∈ es, ¬IsTrigger G t i e) →
      IsEdgeChain G es (t (i, b)) (t (j', b')) → False from
    this es₀.length es₀ b₁ j b₂ rfl hij.symm hes₀ hch₀
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro es b j' b' hlen hj' hnt hch
    cases es with
    | nil =>
      exact hj' (congrArg Prod.fst (ht hch)).symm
    | cons e₁ rest =>
      let ω : E → Bool := fun e => decide (e ∈ e₁ :: rest)
      have hconn_ij : G.conn ω (t (i, b)) (t (j', b')) := conn_of_isEdgeChain hch
      have hnot_forb := termPartition_notMem_forbidden_of_fullSupport hp hsupp ω
      have hguard : G.conn ω (t (i, false)) (t (i, true)) := by
        by_contra hni
        exact hnot_forb ⟨i, hni, b, (j', b'), fun h => hj' (congrArg Prod.fst h), hconn_ij⟩
      have hnotb : G.conn ω (t (i, !b)) (t (i, b)) := by
        cases b
        · exact (G.conn ω).symm' hguard
        · exact hguard
      have hne_b : t (i, !b) ≠ t (i, b) := fun h => by
        have := congrArg Prod.snd (ht h)
        cases b <;> simp at this
      obtain ⟨e, he_open, hx⟩ := exists_mem_of_conn_ne hnotb hne_b
      have he_mem : e ∈ e₁ :: rest := of_decide_eq_true he_open
      obtain ⟨w, hmem1, _, hrest⟩ := hch
      rcases List.mem_cons.1 he_mem with rfl | hmem_rest
      · have htrig : IsTrigger G t i e := by
          cases b
          · exact ⟨hmem1, hx⟩
          · exact ⟨hx, hmem1⟩
        exact hnt e (List.mem_cons_self ..) htrig
      · obtain ⟨es', hlen', hsub', hch'⟩ := exists_suffix_isEdgeChain hrest hmem_rest hx
        have hlt : es'.length < n := by rw [← hlen, List.length_cons]; omega
        exact ih es'.length hlt es' (!b) j' b' rfl hj'
          (fun f hf => hnt f (List.mem_cons_of_mem _ (hsub' f hf))) hch'

end Percolation.SmallDefinable
