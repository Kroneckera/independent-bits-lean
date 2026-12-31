/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Elimination.Transfer
public import Percolation.Network.EdgeInduction

/-!
# Protected vertices

Let `a` be a vertex of a finite network, `U` a set of active vertices, `R` a set of protected
vertices, and `S` a set of pairs of protected vertices. The event `Network.apart a U R S` says that
`a`, `U` and `R` are not joined to each other and that no pair in `S` is joined. If `U` is one
vertex and `S` consists of all pairs of different elements of `R`, then it says that the vertices
in `{a} ∪ U ∪ R` are pairwise not joined.

* `Network.bernExp_apart_eq`: explore the cluster `T` of `R` first. Off `T` the network is fresh, so
  the event `a ≁ U` may be replaced by its probability `Network.missProb a U T` in the network
  without `T`.
* `Network.missProb_peel`: this probability along one hyperedge at `U`.
* `Network.apart_mul_le`: under the condition that `a` is not joined to a set `X`, the event that
  `a` is joined to `N` and the event that the pairs in `S` are not joined are positively
  correlated, if `S` consists of pairs in `X`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] [Fintype V] (G : Network V E)

/-! ### The events -/

/-- The event that `a`, the active set `U` and the protected set `R` are not joined to each other,
and that no pair in `S` is joined. -/
def apart (a : V) (U R : Finset V) (S : Set (V × V)) : Set (E → Bool) :=
  {ω | a ∉ G.cluster ω U ∧ a ∉ G.cluster ω R ∧ Disjoint U (G.cluster ω R) ∧
    ∀ q ∈ S, ¬G.conn ω q.1 q.2}

variable {G} in
omit [DecidableEq V] in
/-- Membership in `Network.apart`. -/
theorem mem_apart {a : V} {U R : Finset V} {S : Set (V × V)} {ω : E → Bool} :
    ω ∈ G.apart a U R S ↔ a ∉ G.cluster ω U ∧ a ∉ G.cluster ω R ∧ Disjoint U (G.cluster ω R) ∧
      ∀ q ∈ S, ¬G.conn ω q.1 q.2 :=
  Iff.rfl

variable {G} in
/-- **The event for all pairs.** If the active set is one vertex `b` and `S` consists of all pairs
of different protected vertices, the event `Network.apart` says that the vertices in `{a, b} ∪ R`
are pairwise not joined. -/
theorem mem_apart_iff_pairwise {a b : V} {R : Finset V} (hab : a ≠ b) (ha : a ∉ R) (hb : b ∉ R)
    {ω : E → Bool} :
    ω ∈ G.apart a {b} R {q | q.1 ∈ R ∧ q.2 ∈ R ∧ q.1 ≠ q.2} ↔
      ((insert a (insert b R) : Finset V) : Set V).Pairwise fun x y => ¬G.conn ω x y := by
  have : Std.Symm fun x y => ¬G.conn ω x y := ⟨fun x y h h' => h ((G.conn ω).symm' h')⟩
  rw [coe_insert, coe_insert, Set.pairwise_insert_of_symm, Set.pairwise_insert_of_symm, mem_apart,
    disjoint_singleton_left]
  have h1 : a ∉ G.cluster ω {b} ↔ ¬G.conn ω a b := by rw [mem_cluster_singleton_comm]
  have h2 : ∀ x, x ∉ G.cluster ω R ↔ ∀ y ∈ R, ¬G.conn ω x y := fun x => by
    rw [mem_cluster]
    push Not
    exact forall₂_congr fun y _ => not_congr (G.conn ω).comm'
  rw [h1, h2, h2]
  simp only [Set.mem_insert_iff, mem_coe, forall_eq_or_imp, Set.mem_ofPred_eq, Prod.forall,
    Set.Pairwise]
  constructor
  · rintro ⟨h1, h3, h4, h5⟩
    exact ⟨⟨fun x hx y hy hxy => h5 x y ⟨hx, hy, hxy⟩, fun y hy _ => h4 y hy⟩, fun _ => h1,
      fun y hy _ => h3 y hy⟩
  · rintro ⟨⟨h5, h4⟩, h1, h3⟩
    exact ⟨h1 hab, fun y hy => h3 y hy fun h => ha (h ▸ hy),
      fun y hy => h4 y hy fun h => hb (h ▸ hy), fun x y h => h5 h.1 h.2.1 h.2.2⟩

/-- The probability that `a` is not joined to `U` in the network without the vertices of `T`. -/
noncomputable def missProb [Fintype E] [DecidableEq E] (p : E → ℝ) (a : V) (U T : Finset V) : ℝ :=
  bernProb p {ω | a ∉ G.cluster (G.avoid T ω) U}

/-- Unfolding of `Network.missProb`. -/
theorem missProb_def [Fintype E] [DecidableEq E] (p : E → ℝ) (a : V) (U T : Finset V) :
    G.missProb p a U T = bernProb p {ω | a ∉ G.cluster (G.avoid T ω) U} :=
  rfl

/-- The configuration with the hyperedges that meet `W`; the others are closed. -/
def touching (W : Finset V) (ω : E → Bool) : E → Bool :=
  fun e => ω e && decide (¬Disjoint (G.members e) W)

/-- The clusters inside the cluster of `R` are decided by the hyperedges that meet it. -/
theorem conn_touching_iff {ω : E → Bool} {R : Finset V} {x : V} (hx : x ∈ R) (y : V) :
    G.conn (G.touching (G.cluster ω R) ω) x y ↔ G.conn ω x y := by
  have h : G.cluster (G.touching (G.cluster ω R) ω) {x} = G.cluster ω {x} := by
    refine cluster_eq_of_forall_not_disjoint fun e he => ?_
    have hR : G.cluster ω {x} ⊆ G.cluster ω R := G.cluster_mono_right ω (singleton_subset_iff.2 hx)
    have he' : ¬Disjoint (G.members e) (G.cluster ω R) := fun h => he (h.mono_right hR)
    simp [touching, he']
  rw [← mem_cluster_singleton, ← mem_cluster_singleton, h]

variable [Fintype E] [DecidableEq E]

/-! ### The fresh exterior -/

/-- **The fresh exterior of the protected clusters.** Explore the cluster `T` of `R` first. The
event `a ≁ U` may be replaced by its probability in the network without `T`. -/
theorem bernExp_apart_eq (p : E → ℝ) (a : V) (U R : Finset V) {S : Set (V × V)}
    (hS : ∀ q ∈ S, q.1 ∈ R) (g : Finset V → ℝ) :
    bernExp p ((G.apart a U R S).indicator fun ω => g (G.cluster ω R)) =
      bernExp p ((G.apart a ∅ R S ∩ {ω | Disjoint U (G.cluster ω R)}).indicator fun ω =>
        g (G.cluster ω R) * G.missProb p a U (G.cluster ω R)) := by
  classical
  -- `Q ω`: no pair in `S` is joined
  obtain ⟨Q, hQ⟩ : ∃ Q : (E → Bool) → Prop, ∀ ω, Q ω ↔ ∀ q ∈ S, ¬G.conn ω q.1 q.2 :=
    ⟨_, fun _ => Iff.rfl⟩
  have key := G.bernExp_cluster_strong p ∅ R
    (fun W ω => if a ∉ W ∧ Disjoint U W ∧ Q (G.touching W ω) then g W else 0)
    (fun W ω => if a ∉ G.cluster (G.avoid W ω) U then 1 else 0)
    (fun W ω ω' h => by
      have : G.touching W ω = G.touching W ω' := by
        funext e
        by_cases he : Disjoint (G.members e) W
        · simp [touching, he]
        · simp [touching, h e (mem_readSet.2 ⟨disjoint_empty_right _, he⟩)]
      simp only [this])
    (fun W ω ω' h => by
      have : G.avoid W ω = G.avoid W ω' := G.dependsOn_avoid W fun e he =>
        h e fun h' => h'.2 he
      simp only [this])
  simp only [avoid_empty] at key
  have hiff : ∀ ω : E → Bool, (a ∉ G.cluster ω R ∧ Disjoint U (G.cluster ω R) ∧
      Q (G.touching (G.cluster ω R) ω)) ↔
      ω ∈ G.apart a ∅ R S ∩ {ω | Disjoint U (G.cluster ω R)} := fun ω => by
    have : Q (G.touching (G.cluster ω R) ω) ↔ Q ω := by
      rw [hQ, hQ]
      exact forall₂_congr fun q hq => not_congr (G.conn_touching_iff (hS q hq) q.2)
    rw [this, hQ, Set.mem_inter_iff, mem_apart, cluster_empty]
    simp only [notMem_empty, not_false_eq_true, true_and, disjoint_empty_left, Set.mem_ofPred_eq]
    tauto
  have hA : ∀ ω : E → Bool, ω ∈ G.apart a U R S ↔
      ω ∈ G.apart a ∅ R S ∩ {ω | Disjoint U (G.cluster ω R)} ∧ a ∉ G.cluster ω U := fun ω => by
    rw [Set.mem_inter_iff, mem_apart, mem_apart, cluster_empty]
    simp only [notMem_empty, not_false_eq_true, true_and, disjoint_empty_left, Set.mem_ofPred_eq]
    tauto
  simp only [hiff, bernExp_ite_one] at key
  refine (bernExp_congr p fun ω => ?_).trans (key.trans (bernExp_congr p fun ω => ?_))
  · by_cases h : ω ∈ G.apart a ∅ R S ∩ {ω | Disjoint U (G.cluster ω R)}
    · rw [ite_eq_left h, G.cluster_avoid_cluster U R ω h.2, Set.indicator_apply]
      by_cases ha : a ∈ G.cluster ω U <;> simp [hA, h, ha]
    · rw [ite_eq_right h, zero_mul, Set.indicator_of_notMem fun h' => h ((hA ω).1 h').1]
  · by_cases h : ω ∈ G.apart a ∅ R S ∩ {ω | Disjoint U (G.cluster ω R)}
    · rw [ite_eq_left h, Set.indicator_of_mem h, missProb_def]
    · rw [ite_eq_right h, zero_mul, Set.indicator_of_notMem h]

/-! ### One hyperedge at the active set -/

/-- **One hyperedge at the active set.** If `e` meets `T`, it is deleted with `T`. Otherwise the
probability that `a` is not joined to `U` in the network without `T` is the mean of its values for
`e` closed and open. -/
theorem missProb_peel (p : E → ℝ) (a : V) {U : Finset V} (T : Finset V) {e : E}
    (he : ¬Disjoint (G.members e) U) :
    G.missProb p a U T = if Disjoint (G.members e) T then
      (1 - p e) * (G.erase e).missProb p a U T +
        p e * (G.erase e).missProb p a (U ∪ G.members e) T else (G.erase e).missProb p a U T := by
  split_ifs with hT
  · exact G.bernProb_cluster_avoid_peel p hT he fun K => a ∉ K
  · rw [missProb_def, missProb_def]
    congr 1
    ext ω
    have hc : G.avoid T ω e = false := by simp [avoid_apply, hT]
    have hupd : G.avoid T ω = Function.update ((G.erase e).avoid T ω) e false := by
      funext f
      rcases eq_or_ne f e with rfl | hf
      · simp [hc]
      · simp [avoid_apply, hf]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, G.cluster_eq_erase_of_closed hc U, hupd,
      G.erase_cluster_update]

section Bounds

variable {p : E → ℝ} (hp : IsBias p) {a : V} {U : Finset V}
include hp

/-- Miss probabilities are nonnegative. -/
theorem missProb_nonneg (T : Finset V) : 0 ≤ G.missProb p a U T :=
  bernProb_nonneg hp _

/-- Miss probabilities are at most one. -/
theorem missProb_le_one (T : Finset V) : G.missProb p a U T ≤ 1 :=
  bernProb_le_one hp _

/-- More active vertices are more often joined to `a`. -/
theorem missProb_anti {U' : Finset V} (h : U ⊆ U') (T : Finset V) :
    G.missProb p a U' T ≤ G.missProb p a U T :=
  bernProb_mono hp fun _ hω ha => hω (G.cluster_mono_right _ h ha)

/-- If no hyperedge is surely open, `a` misses every set that does not contain it with positive
probability. -/
theorem missProb_pos (hp₁ : ∀ e, p e < 1) (ha : a ∉ U) (T : Finset V) :
    0 < G.missProb p a U T := by
  refine bernProb_pos_of_closed_mem hp hp₁ fun h => ha ?_
  have h1 := G.cluster_mono (G.avoid_le T fun _ => false) U h
  obtain ⟨u, hu, hua⟩ := mem_cluster.1 h1
  rw [conn_false] at hua
  exact (show u = a from hua) ▸ hu

end Bounds

/-! ### Contacts -/

/-- **The contact rate** of the vertex `i`: all hyperedges that contain `a` and `i` are closed with
the probability `exp (-contactRate p a i)` (`Network.exp_neg_contactRate`). -/
noncomputable def contactRate (p : E → ℝ) (a i : V) : ℝ :=
  ∑ e with a ∈ G.members e ∧ i ∈ G.members e, -Real.log (1 - p e)

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
/-- Unfolding of `Network.contactRate`. -/
theorem contactRate_def [DecidableEq V] (p : E → ℝ) (a i : V) :
    G.contactRate p a i = ∑ e with a ∈ G.members e ∧ i ∈ G.members e, -Real.log (1 - p e) :=
  rfl

omit [Fintype V] in
/-- All hyperedges that contain `a` and `i` are closed with the probability
`exp (-contactRate p a i)`. -/
theorem exp_neg_contactRate {p : E → ℝ} (hp₁ : ∀ e, p e < 1) (a i : V) :
    Real.exp (-G.contactRate p a i) =
      bernProb p {ω | ∀ e, a ∈ G.members e → i ∈ G.members e → ω e = false} := by
  have h := bernProb_forall_mem_false p {e | a ∈ G.members e ∧ i ∈ G.members e}
  simp only [mem_filter_univ, and_imp] at h
  rw [h, contactRate_def, sum_neg_distrib, neg_neg, Real.exp_sum]
  exact prod_congr rfl fun e _ => Real.exp_log (sub_pos.2 (hp₁ e))

omit [Fintype V] [DecidableEq E] in
/-- Contact rates are nonnegative. -/
theorem contactRate_nonneg {p : E → ℝ} (hp : IsBias p) (hp₁ : ∀ e, p e < 1) (a i : V) :
    0 ≤ G.contactRate p a i :=
  sum_nonneg fun e _ => neg_nonneg.2
    (Real.log_nonpos (sub_pos.2 (hp₁ e)).le (sub_le_self 1 (hp e).1))

omit [Fintype V] in
/-- A hyperedge without `a` does not contribute to the contact rates. -/
theorem contactRate_erase (p : E → ℝ) {a : V} {e : E} (he : a ∉ G.members e) (i : V) :
    (G.erase e).contactRate p a i = G.contactRate p a i := by
  refine sum_congr (filter_congr fun f _ => ?_) fun _ _ => rfl
  rcases eq_or_ne f e with rfl | hf
  · simp [he]
  · rw [G.members_erase_of_ne hf]

/-- **An active set with contacts only.** If every edge that meets the active set `U` contains `a`,
then the logarithm of the miss probability is the sum of the contact rates over `U`. -/
theorem neg_log_missProb_eq_sum (hG : G.IsBond) {p : E → ℝ} (hp₁ : ∀ e, p e < 1)
    {a : V} {U T : Finset V} (haU : a ∉ U) (haT : a ∉ T) (hUT : Disjoint U T)
    (h : ∀ e, ¬Disjoint (G.members e) U → a ∈ G.members e) :
    -Real.log (G.missProb p a U T) = ∑ i ∈ U, G.contactRate p a i := by
  classical
  have hset : {ω | a ∉ G.cluster (G.avoid T ω) U} =
      {ω | ∀ e ∈ ({e | ¬Disjoint (G.members e) U} : Finset E), ω e = false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_filter_univ]
    refine ⟨fun hω e he => ?_, fun hω ha => haU ?_⟩
    · by_contra hc
      obtain ⟨x, hx, hex⟩ := hG.exists_eq_pair haU he (h e he)
      have hdis : Disjoint (G.members e) T := by
        rw [hex, disjoint_insert_left, disjoint_singleton_left]
        exact ⟨haT, disjoint_left.1 hUT hx⟩
      exact hω (G.members_subset_cluster (G.avoid_eq_true.2 ⟨by simpa using hc, hdis⟩)
        (fun hd => he (hd.mono_right (G.subset_cluster _ U))) (h e he))
    · refine G.cluster_subset (ω := G.avoid T ω) subset_rfl (fun e he hd => ?_) ha
      have := hω e hd
      rw [(G.avoid_eq_true.1 he).1] at this
      exact absurd this (by simp)
  rw [missProb_def, hset, bernProb_forall_mem_false, Real.log_prod fun e _ => ?_,
    ← sum_neg_distrib]
  · simp only [contactRate_def, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    split_ifs with he
    · symm
      refine sum_eq_zero fun i hi => ite_eq_right fun hc => ?_
      exact disjoint_left.1 he hc.2 hi
    · obtain ⟨x, hx, hex⟩ := hG.exists_eq_pair haU he (h e he)
      rw [sum_eq_single x, ite_eq_left (by simp [hex])]
      · intro i hi hix
        refine ite_eq_right fun ⟨_, hc⟩ => ?_
        rw [hex, mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        exacts [haU hi, hix rfl]
      · exact fun hc => absurd hx hc
  · exact (sub_pos.2 (hp₁ e)).ne'

/-! ### A positive correlation -/

omit [DecidableEq V] in
/-- **Conditional association with separated pairs.** Let `S` be a set of pairs in `X`. Given that
`a` is not joined to `X`, the event that `a` is joined to `N` and the event that no pair in `S` is
joined are positively correlated: both become more likely as the cluster of `a` grows. -/
theorem apart_mul_le {p : E → ℝ} (hp : IsBias p) (a : V) (N X : Finset V) {S : Set (V × V)}
    (hS : ∀ q ∈ S, q.1 ∈ X) :
    bernProb p {ω | a ∉ G.cluster ω X ∧ a ∈ G.cluster ω N} * bernProb p (G.apart a ∅ X S) ≤
      bernProb p {ω | a ∉ G.cluster ω X} *
        bernProb p (G.apart a ∅ X S ∩ {ω | a ∈ G.cluster ω N}) := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : (E → Bool) → Prop, ∀ ω, Q ω ↔ ∀ q ∈ S, ¬G.conn ω q.1 q.2 :=
    ⟨_, fun _ => Iff.rfl⟩
  have hQmono : ∀ {ω ω' : E → Bool}, ω ≤ ω' → Q ω' → Q ω := fun h h' =>
    (hQ _).2 fun q hq hc => (hQ _).1 h' q hq (G.conn_mono h hc)
  have hQa : ∀ ω : E → Bool, a ∉ G.cluster ω X →
      (Q (G.avoid (G.cluster ω {a}) ω) ↔ Q ω) := fun ω ha => by
    rw [hQ, hQ]
    refine forall₂_congr fun q hq => not_congr ?_
    rw [← mem_cluster_singleton, ← mem_cluster_singleton, G.cluster_avoid_cluster]
    rw [disjoint_singleton_left, G.mem_cluster_comm]
    exact fun h => ha (G.cluster_mono_right ω (singleton_subset_iff.2 (hS q hq)) h)
  have hdis : ∀ ω : E → Bool, Disjoint {a} (G.cluster ω X) ↔ a ∉ G.cluster ω X := fun ω =>
    disjoint_singleton_left
  have hdis' : ∀ ω : E → Bool, Disjoint (G.cluster ω {a}) X ↔ a ∉ G.cluster ω X := fun ω => by
    rw [disjoint_comm, ← G.disjoint_cluster_comm, disjoint_singleton_left]
  set f : Finset V → ℝ := fun C => if (N ∩ C).Nonempty then 1 else 0
  set g : Finset V → ℝ := fun C => bernProb p {ω | Q (G.avoid C ω)}
  have hf : Monotone f := fun C C' h => by
    simp only [f]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.mono (inter_subset_inter_left h)) h2
    · exact zero_le_one
    · exact le_rfl
  have hg : Monotone g := fun C C' h => bernProb_mono hp fun ω hω => hQmono (G.avoid_anti h ω) hω
  -- a factor that depends on the cluster of `a` may be carried along
  have key : ∀ φ : Finset V → ℝ, G.rootedWeight p {a} X (fun C => φ C * g C) =
      bernExp p ((G.apart a ∅ X S).indicator fun ω => φ (G.cluster ω {a})) := fun φ => by
    have h := G.bernExp_cluster_fresh p ∅ {a} (fun C => if Disjoint C X then φ C else 0)
      fun _ ω => if Q ω then 1 else 0
    simp only [avoid_empty, bernExp_ite_one] at h
    rw [rootedWeight_apply]
    refine Eq.trans (bernExp_congr p fun ω => ?_) (h.symm.trans (bernExp_congr p fun ω => ?_))
    · by_cases ha : a ∈ G.cluster ω X <;> simp [hdis', ha, g]
    · have hmem : ω ∈ G.apart a ∅ X S ↔ a ∉ G.cluster ω X ∧ Q ω := by
        rw [mem_apart, hQ, cluster_empty]
        simp
      by_cases ha : a ∈ G.cluster ω X
      · simp [hdis', ha, hmem]
      · by_cases hq : Q ω <;> simp [hdis', ha, hmem, hq, hQa ω ha]
  have h := G.rootedWeight_mul_le hp {a} X hf hg
  have e1 : G.rootedWeight p {a} X f = bernProb p {ω | a ∉ G.cluster ω X ∧ a ∈ G.cluster ω N} := by
    rw [rootedWeight_apply, ← bernExp_ite_one]
    refine bernExp_congr p fun ω => ?_
    simp only [hdis, f, ← mem_cluster_iff_inter_nonempty, ite_and]
  have e2 : G.rootedWeight p {a} X g = bernProb p (G.apart a ∅ X S) := by
    have := key fun _ => 1
    simp only [one_mul] at this
    exact this
  have e3 : G.avoidProb p {a} X = bernProb p {ω | a ∉ G.cluster ω X} := by
    rw [avoidProb_apply, ← bernExp_ite_one]
    exact bernExp_congr p fun ω => by simp only [hdis]
  have e4 : G.rootedWeight p {a} X (fun C => f C * g C) =
      bernProb p (G.apart a ∅ X S ∩ {ω | a ∈ G.cluster ω N}) := by
    rw [key, bernProb_def]
    refine bernExp_congr p fun ω => ?_
    have hmem : (N ∩ G.cluster ω {a}).Nonempty ↔ a ∈ G.cluster ω N :=
      G.mem_cluster_iff_inter_nonempty.symm
    by_cases h1 : ω ∈ G.apart a ∅ X S <;> by_cases h2 : a ∈ G.cluster ω N <;>
      simp [f, hmem, h1, h2, -mem_cluster]
  rwa [e1, e2, e3, e4] at h

end Percolation.Network
