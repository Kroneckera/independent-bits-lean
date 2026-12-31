/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Event
public import Percolation.FourPoint.Defs
public import Percolation.Network.Deletion
public import Percolation.Network.FreshExterior

/-!
# Two outer clusters and the oriented deletion inequality

Outline: `GUIDE.md` §9.5. Source: the oriented four-point deletion inequality via the two outer
clusters.

Let `A` be the event that `a` and `b` are joined, `F` the event that `c` and `d` are joined, but
neither after the deletion of `a` nor after the deletion of `b`, and `F→` its part where `c` is
joined to `a` after the deletion of `b`.

* The order of the deleted vertices (`Network.IsBond.conn_avoid_of_oriented`), from the deletion
  lemmas of `Network/Deletion`: a connection destroyed by the deletion of `z` passes through `z`
  (`Network.conn_of_not_conn_avoid`), and in bond percolation it leaves the cluster of `y` in
  `ω - z` through an edge at `z` (`Network.IsBond.conn_avoid_of_not_conn_avoid`).
* `Network.outerPair a b c d`: `c` is joined to `a` after the deletion of `b`, `d` to `b` after the
  deletion of `a`, and `c`, `d` are joined after neither deletion. For `a ≠ b` it contains `F→`,
  and `a`, `b` are joined on `F→` (`Network.IsBond.subset_outerPair`); its part off `A` is contained
  in `{ac | bd}`.
* `Network.IsBond.bernProb_outerPair_inter_le`: `P(outerPair ∩ A) ≤ P(A) P(outerPair)`. Given the
  cluster `W` of `{c, d}` after the deletion of `a` and `b`, `outerPair` is decided by the
  hyperedges that meet `W`, and on it `A` is the connection of `a` and `b` in `ω - W`, whose
  probability is at most `P(A)`.
* `Network.IsBond.orientedDeletion_left`: `P(a ≁ b) P(F→) ≤ P(a ∼ b) P(ac | bd)`, and
  `Network.IsBond.orientedDeletion`: `P(a ≁ b) P(F) ≤ P(a ∼ b) ε`.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [DecidableEq V] {G : Network V E}

/-! ### The two outer clusters -/

variable (G) in
/-- The event of two outer clusters: `c` is joined to `a` after the deletion of `b`, `d` is joined
to `b` after the deletion of `a`, and `c` and `d` are joined after neither deletion. -/
def outerPair (a b c d : V) : Set (E → Bool) :=
  {ω | G.conn (G.avoid {b} ω) a c ∧ G.conn (G.avoid {a} ω) b d ∧ ¬G.conn (G.avoid {a} ω) c d ∧
    ¬G.conn (G.avoid {b} ω) c d}

/-- Membership in `Network.outerPair`. -/
@[simp]
theorem mem_outerPair {a b c d : V} {ω : E → Bool} :
    ω ∈ G.outerPair a b c d ↔ G.conn (G.avoid {b} ω) a c ∧ G.conn (G.avoid {a} ω) b d ∧
      ¬G.conn (G.avoid {a} ω) c d ∧ ¬G.conn (G.avoid {b} ω) c d :=
  Iff.rfl

/-- `Network.outerPair` is symmetric under the exchange of `a, c` with `b, d`. -/
theorem outerPair_comm (a b c d : V) : G.outerPair b a d c = G.outerPair a b c d := by
  ext ω
  simp only [mem_outerPair]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, fun h => h4 ((G.conn _).symm' h), fun h => h3 ((G.conn _).symm' h)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, fun h => h4 ((G.conn _).symm' h), fun h => h3 ((G.conn _).symm' h)⟩

/-- Off `A`, the event of two outer clusters is contained in `{ac | bd}`. -/
theorem outerPair_diff_subset (a b c d : V) :
    G.outerPair a b c d ∩ {ω | ¬G.conn ω a b} ⊆
      {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} :=
  fun _ ⟨⟨hac, hbd, _, _⟩, hab⟩ =>
    ⟨G.conn_mono (G.avoid_le _ _) hac, G.conn_mono (G.avoid_le _ _) hbd, hab⟩

section Factorization

variable [Fintype E] [DecidableEq E]

/-- **Factorization over a fresh exterior.** Let `K ω` be a random vertex set, and `Q` an event such
that `K ω = W` and `ω ∈ Q` are decided by the hyperedges that meet `W`. If on `Q` the connection
of `a` and `b` survives the deletion of `K ω`, then `P(Q ∩ A) ≤ P(A) P(Q)`. -/
theorem bernProb_inter_conn_le {p : E → ℝ} (hp : IsBias p) (K : (E → Bool) → Finset V)
    (Q : Set (E → Bool)) (a b : V)
    (hQ : ∀ W, DependsOn (fun ω => K ω = W ∧ ω ∈ Q) {e | ¬Disjoint (G.members e) W})
    (hA : ∀ ω ∈ Q, G.conn ω a b → G.conn (G.avoid (K ω) ω) a b) :
    bernProb p (Q ∩ {ω | G.conn ω a b}) ≤ bernProb p {ω | G.conn ω a b} * bernProb p Q := by
  classical
  obtain ⟨g, hg_def⟩ : ∃ g : Finset V → (E → Bool) → ℝ,
      ∀ W ω, g W ω = if G.conn (G.avoid W ω) a b then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  have hf : ∀ w, DependsOn (fun x => if K x = w then Q.indicator (1 : (E → Bool) → ℝ) x else 0)
      {e | ¬Disjoint (G.members e) w} := fun w x y hxy => by
    have h : (K x = w ∧ x ∈ Q) = (K y = w ∧ y ∈ Q) := hQ w hxy
    simp only [Set.indicator_apply, Pi.one_apply, ← ite_and, h]
  have hg : ∀ w, DependsOn (g w) {e | ¬Disjoint (G.members e) w}ᶜ := fun w x y hxy => by
    have h : G.avoid w x = G.avoid w y :=
      G.dependsOn_avoid w fun e he => hxy e (not_not.2 he)
    rw [hg_def, hg_def, h]
  have key : bernExp p (fun x => Q.indicator (1 : (E → Bool) → ℝ) x * g (K x) x) =
      bernExp p (fun x => Q.indicator (1 : (E → Bool) → ℝ) x * bernExp p (g (K x))) :=
    bernExp_fresh p K (fun w => {e | ¬Disjoint (G.members e) w})
      (fun _ => Q.indicator (1 : (E → Bool) → ℝ)) g hf hg
  have hgle : ∀ W, bernExp p (g W) ≤ bernProb p {ω | G.conn ω a b} := fun W => by
    calc bernExp p (g W) = bernExp p (fun ω => if G.conn (G.avoid W ω) a b then 1 else 0) :=
          bernExp_congr p fun ω => hg_def W ω
      _ = bernProb p {ω | G.conn (G.avoid W ω) a b} :=
          bernExp_ite_one p (fun ω => G.conn (G.avoid W ω) a b)
      _ ≤ bernProb p {ω | G.conn ω a b} :=
          bernProb_mono hp fun ω h => G.conn_mono (G.avoid_le W ω) h
  have hpt : ∀ x, Q.indicator (1 : (E → Bool) → ℝ) x * g (K x) x =
      (Q ∩ {ω | G.conn ω a b}).indicator (1 : (E → Bool) → ℝ) x := by
    intro x
    rw [hg_def]
    by_cases hx : x ∈ Q <;> by_cases hc : G.conn x a b
    · have hd := hA x hx hc
      simp [hx, hc, hd]
    · have hd : ¬G.conn (G.avoid (K x) x) a b := fun h => hc (G.conn_mono (G.avoid_le _ _) h)
      simp [hx, hc, hd]
    · simp [hx, hc]
    · simp [hx, hc]
  have hA_eq : bernProb p (Q ∩ {ω | G.conn ω a b}) =
      bernExp p (fun x => Q.indicator (1 : (E → Bool) → ℝ) x * g (K x) x) := by
    rw [bernProb_def]
    exact bernExp_congr p fun x => (hpt x).symm
  calc bernProb p (Q ∩ {ω | G.conn ω a b})
      = bernExp p (fun x => Q.indicator (1 : (E → Bool) → ℝ) x * g (K x) x) := hA_eq
    _ = bernExp p (fun x => Q.indicator (1 : (E → Bool) → ℝ) x * bernExp p (g (K x))) := key
    _ ≤ bernExp p (fun x => Q.indicator (1 : (E → Bool) → ℝ) x *
          bernProb p {ω | G.conn ω a b}) :=
        bernExp_mono hp fun x => mul_le_mul_of_nonneg_left (hgle (K x))
          (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    _ = bernProb p {ω | G.conn ω a b} * bernProb p Q := by
        rw [bernProb_def p Q, ← bernExp_const_mul]
        exact bernExp_congr p fun x => mul_comm _ _

end Factorization

section Deletion

variable [Finite V]

/-! ### The order of the deleted vertices -/

/-- **The order of the deleted vertices.** In bond percolation with `a ≠ b`, let `c` and `d` be
joined, but neither after the deletion of `a` nor after the deletion of `b`. If `c` is joined to
`a` after the deletion of `b`, then `d` is joined to `b` after the deletion of `a`. -/
theorem IsBond.conn_avoid_of_oriented (hG : G.IsBond) {a b c d : V} (hab : a ≠ b)
    {ω : E → Bool} (hcd : G.conn ω c d) (ha : ¬G.conn (G.avoid {a} ω) c d)
    (hb : ¬G.conn (G.avoid {b} ω) c d) (hca : G.conn (G.avoid {b} ω) c a) :
    G.conn (G.avoid {a} ω) b d := by
  by_contra h
  have hd : G.conn (G.avoid {b} ω) a d :=
    hG.conn_avoid_of_not_conn_avoid hab.symm ((G.conn ω).symm' hcd)
      (fun h' => ha ((G.conn (G.avoid {a} ω)).symm' h'))
      (fun h' => h ((G.conn (G.avoid {a} ω)).symm' h'))
  exact hb ((G.conn (G.avoid {b} ω)).trans' hca hd)

/-- In bond percolation with `a ≠ b`, a connection of `c` and `d` that is destroyed by the deletion
of `a` is oriented: `c` or `d` is joined to `a` after the deletion of `b`. -/
theorem IsBond.conn_avoid_or_conn_avoid (hG : G.IsBond) {a b c d : V} (hab : a ≠ b)
    {ω : E → Bool} (hcd : G.conn ω c d) (ha : ¬G.conn (G.avoid {a} ω) c d) :
    G.conn (G.avoid {b} ω) c a ∨ G.conn (G.avoid {b} ω) d a := by
  by_cases hdb : G.conn (G.avoid {a} ω) d b
  · by_cases hcb : G.conn (G.avoid {a} ω) c b
    · exact absurd ((G.conn (G.avoid {a} ω)).trans' hcb ((G.conn (G.avoid {a} ω)).symm' hdb)) ha
    · have h := hG.conn_avoid_of_not_conn_avoid (y := c) (v := d) (z := a) (u := b)
        hab.symm hcd ha hcb
      exact Or.inl ((G.conn (G.avoid {b} ω)).symm' h)
  · have h := hG.conn_avoid_of_not_conn_avoid (y := d) (v := c) (z := a) (u := b)
      hab.symm ((G.conn ω).symm' hcd) (fun h' => ha ((G.conn (G.avoid {a} ω)).symm' h')) hdb
    exact Or.inr ((G.conn (G.avoid {b} ω)).symm' h)

/-- `F→ ⊆ outerPair ∩ A`: in bond percolation with `a ≠ b`, the oriented deletion event lies
in the event of two outer clusters, and `a` and `b` are joined on it. -/
theorem IsBond.subset_outerPair (hG : G.IsBond) {a b c d : V} (hab : a ≠ b) :
    {ω | G.conn ω c d ∧ ¬G.conn (G.avoid {a} ω) c d ∧ ¬G.conn (G.avoid {b} ω) c d} ∩
        {ω | G.conn (G.avoid {b} ω) c a} ⊆
      G.outerPair a b c d ∩ {ω | G.conn ω a b} := by
  rintro ω ⟨⟨hcd, ha, hb⟩, hca⟩
  have hbd := hG.conn_avoid_of_oriented hab hcd ha hb hca
  refine ⟨⟨(G.conn _).symm' hca, hbd, ha, hb⟩, ?_⟩
  have hca' := G.conn_mono (G.avoid_le {b} ω) hca
  have hbd' := G.conn_mono (G.avoid_le {a} ω) hbd
  exact (G.conn ω).trans' ((G.conn ω).symm' hca')
    ((G.conn ω).trans' hcd ((G.conn ω).symm' hbd'))

end Deletion

section Locality

variable [Fintype V]

/-- Half of the locality of `outerPair`: the connection `a ∼ c` after the deletion of `b` survives
a change of the hyperedges that meet `cluster (avoid {a, b} ω) T`, when `c ∈ T`. -/
private theorem conn_avoid_of_agree {a b c : V} {T : Finset V} (hcT : c ∈ T) (hac : a ≠ c)
    {ω ω' : E → Bool} (h1 : G.conn (G.avoid {b} ω) a c)
    (h : ∀ e, ¬Disjoint (G.members e) (G.cluster (G.avoid {a, b} ω) T) → ω e = ω' e) :
    G.conn (G.avoid {b} ω') a c := by
  have hS : G.avoid {a} (G.avoid {b} ω) = G.avoid {a, b} ω := by
    rw [avoid_avoid_eq_union, ← Finset.insert_eq]
  have hCW : G.cluster (G.avoid {a, b} ω) {c} ⊆ G.cluster (G.avoid {a, b} ω) T :=
    G.cluster_mono_right _ (Finset.singleton_subset_iff.2 hcT)
  have hcond : ¬G.conn (G.avoid {a} (G.avoid {b} ω)) c a := fun hca =>
    hac (Finset.mem_singleton.1 (mem_of_mem_cluster_avoid (Finset.mem_singleton_self a)
      (mem_cluster.2 ⟨c, Finset.mem_singleton_self c, hca⟩)))
  obtain ⟨e, hbe, hae, hmeet⟩ := exists_exit_of_not_conn_avoid ((G.conn _).symm' h1) hcond
  rw [hS] at hmeet
  obtain ⟨hωe, hbd⟩ := G.avoid_eq_true.1 hbe
  have hWe : ¬Disjoint (G.members e) (G.cluster (G.avoid {a, b} ω) T) :=
    fun hd => hmeet (Finset.disjoint_of_subset_right hCW hd)
  have hbe' : G.avoid {b} ω' e = true := G.avoid_eq_true.2 ⟨by rwa [← h e hWe], hbd⟩
  have hEq : G.cluster (G.avoid {a, b} ω') {c} = G.cluster (G.avoid {a, b} ω) {c} :=
    cluster_eq_of_forall_not_disjoint fun x hx => by
      rw [avoid_apply, avoid_apply, h x fun hd => hx (hd.mono_right hCW)]
  obtain ⟨w, hwe, hwC⟩ := Finset.not_disjoint_iff.1 hmeet
  rw [← hEq] at hwC
  obtain ⟨u, hu, huw⟩ := mem_cluster.1 hwC
  rw [Finset.mem_singleton.1 hu] at huw
  exact (G.conn _).trans' (conn_of_mem_members hbe' hae hwe)
    ((G.conn _).symm' (G.conn_mono (G.avoid_anti (Finset.subset_insert a {b}) ω') huw))

/-- Half of the locality of `outerPair`: the connection `c ∼ d` is destroyed by the deletion of `a`
after a change of the hyperedges that meet `cluster (avoid {a, b} ω) T`, when `c ∈ T`. -/
private theorem not_conn_avoid_of_agree (hG : G.IsBond) {a b c d : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {T : Finset V} (hcT : c ∈ T) {ω ω' : E → Bool}
    (h2 : G.conn (G.avoid {a} ω) b d) (h3 : ¬G.conn (G.avoid {a} ω) c d)
    (h : ∀ e, ¬Disjoint (G.members e) (G.cluster (G.avoid {a, b} ω) T) → ω e = ω' e) :
    ¬G.conn (G.avoid {a} ω') c d := by
  set C := G.cluster (G.avoid {a, b} ω) {c} with hC
  have hCW : C ⊆ G.cluster (G.avoid {a, b} ω) T :=
    G.cluster_mono_right _ (Finset.singleton_subset_iff.2 hcT)
  have hcC : c ∈ C := mem_cluster.2 ⟨c, Finset.mem_singleton_self c, (G.conn _).refl' c⟩
  have haC : a ∉ C := fun ha => hac (Finset.mem_singleton.1
    (mem_of_mem_cluster_avoid (Finset.mem_insert_self a {b}) ha))
  have hbC : b ∉ C := fun hb => hbc (Finset.mem_singleton.1
    (mem_of_mem_cluster_avoid (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hb))
  -- an open hyperedge through `b` never meets `C`
  have K : ∀ e, ω e = true → b ∈ G.members e → Disjoint (G.members e) C := by
    intro e he hbe
    rw [Finset.disjoint_left]
    intro w hwe hwC
    have hbw : b ≠ w := fun hbw => hbC (by rw [hbw]; exact hwC)
    have hme := hG.members_eq_pair hbe hwe hbw
    have haE : a ∉ G.members e := fun hae => by
      rw [hme, Finset.mem_insert, Finset.mem_singleton] at hae
      rcases hae with h' | h'
      · exact hab h'
      · exact haC (by rw [h']; exact hwC)
    have hopen : G.avoid {a} ω e = true :=
      G.avoid_eq_true.2 ⟨he, Finset.disjoint_singleton_right.2 haE⟩
    have hbw' : G.conn (G.avoid {a} ω) b w := conn_of_mem_members hopen hbe hwe
    have hcw : G.conn (G.avoid {a} ω) c w := by
      obtain ⟨u, hu, huw⟩ := mem_cluster.1 hwC
      rw [Finset.mem_singleton.1 hu] at huw
      exact G.conn_mono (G.avoid_anti (Finset.singleton_subset_iff.2
        (Finset.mem_insert_self a {b})) ω) huw
    exact h3 ((G.conn _).trans' ((G.conn _).symm' ((G.conn _).trans' hbw'
      ((G.conn _).symm' hcw))) h2)
  have hsub : G.cluster (G.avoid {a} ω') {c} ⊆ C := by
    refine G.cluster_subset (Finset.singleton_subset_iff.2 hcC) ?_
    intro e he hmeet
    obtain ⟨hω'e, hae⟩ := G.avoid_eq_true.1 he
    have hWe : ¬Disjoint (G.members e) (G.cluster (G.avoid {a, b} ω) T) :=
      fun hd => hmeet (Finset.disjoint_of_subset_right hCW hd)
    have hωe : ω e = true := by
      rw [h e hWe]
      exact hω'e
    have hbn : b ∉ G.members e := fun hb => hmeet (K e hωe hb)
    have hopen : G.avoid {a, b} ω e = true :=
      G.avoid_eq_true.2 ⟨hωe, Finset.disjoint_insert_right.2
        ⟨Finset.disjoint_singleton_right.1 hae, Finset.disjoint_singleton_right.2 hbn⟩⟩
    exact G.members_subset_cluster hopen hmeet
  intro hcd
  have hdC : d ∉ C := fun hd => by
    obtain ⟨u, hu, hud⟩ := mem_cluster.1 hd
    rw [Finset.mem_singleton.1 hu] at hud
    exact h3 (G.conn_mono (G.avoid_anti (Finset.singleton_subset_iff.2
      (Finset.mem_insert_self a {b})) ω) hud)
  exact hdC (hsub (mem_cluster.2 ⟨c, Finset.mem_singleton_self c, hcd⟩))

/-- **Locality of the outer clusters.** For distinct terminals in bond percolation, whether
`outerPair` holds is decided by the hyperedges that meet the cluster of `{c, d}` after the
deletion of `a` and `b`. -/
theorem IsBond.mem_outerPair_of_agree (hG : G.IsBond) {a b c d : V} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {ω ω' : E → Bool}
    (h : ∀ e, ¬Disjoint (G.members e) (G.cluster (G.avoid {a, b} ω) {c, d}) → ω e = ω' e)
    (hω : ω ∈ G.outerPair a b c d) : ω' ∈ G.outerPair a b c d := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_outerPair.1 hω
  have hsw : ∀ e, ¬Disjoint (G.members e) (G.cluster (G.avoid {b, a} ω) {d, c}) →
      ω e = ω' e := by
    rw [Finset.pair_comm b a, Finset.pair_comm d c]
    exact h
  rw [mem_outerPair]
  refine ⟨conn_avoid_of_agree (Finset.mem_insert_self c {d}) hac h1 h,
    conn_avoid_of_agree (a := b) (b := a) (c := d) (Finset.mem_insert_self d {c}) hbd h2 hsw,
    not_conn_avoid_of_agree hG hab hac hbc (Finset.mem_insert_self c {d}) h2 h3 h, ?_⟩
  intro hcd
  exact not_conn_avoid_of_agree hG hab.symm hbd had (Finset.mem_insert_self d {c}) h1
    (fun hdc => h4 ((G.conn _).symm' hdc)) hsw ((G.conn _).symm' hcd)

/-- A connection of `u` and `w` after the deletion of `S` survives the deletion of `T ⊆ S`. -/
private theorem conn_avoid_of_mem_cluster {S T : Finset V} {ω : E → Bool} {u w : V}
    (hTS : T ⊆ S) (h : w ∈ G.cluster (G.avoid S ω) {u}) : G.conn (G.avoid T ω) u w := by
  obtain ⟨r, hr, hc⟩ := mem_cluster.1 h
  rw [Finset.mem_singleton.1 hr] at hc
  exact G.conn_mono (G.avoid_anti hTS ω) hc

omit [Fintype V] in
/-- Boundary of a cluster `T` with roots `p, q`: if `q` is not joined to `T` after the deletion of
`p`, an open hyperedge meeting `T` lies in `insert p T`. -/
private theorem members_subset_insert_of_not_conn {p q : V} {T : Finset V} {ω : E → Bool}
    (hG : G.IsBond) (hpq : p ≠ q) (hp : p ∉ T) (hq : q ∉ T)
    (hT : ∀ w ∈ T, ¬G.conn (G.avoid {p} ω) q w)
    (hclosed : ∀ e, ω e = true → Disjoint (G.members e) {p, q} →
      ¬Disjoint (G.members e) T → G.members e ⊆ T)
    {e : E} (he : ω e = true) (hm : ¬Disjoint (G.members e) T) :
    G.members e ⊆ insert p T := by
  obtain ⟨w, hwe, hwT⟩ := Finset.not_disjoint_iff.1 hm
  have hwp : w ≠ p := fun h => hp (by rw [← h]; exact hwT)
  have hwq : w ≠ q := fun h => hq (by rw [← h]; exact hwT)
  rcases em (p ∈ G.members e) with hpe | hpe <;>
    rcases em (q ∈ G.members e) with hqe | hqe
  · rw [hG.members_eq_pair hpe hqe hpq] at hwe
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwe
    rcases hwe with h | h
    · exact (hwp h).elim
    · exact (hwq h).elim
  · rw [hG.members_eq_pair hpe hwe hwp.symm]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hwT
  · have hopen : G.avoid {p} ω e = true :=
      G.avoid_eq_true.2 ⟨he, Finset.disjoint_singleton_right.2 hpe⟩
    exact (hT w hwT (conn_of_mem_members hopen hqe hwe)).elim
  · have hd : Disjoint (G.members e) {p, q} := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · exact hpe hx
      · exact hqe hx
    exact (hclosed e he hd hm).trans (Finset.subset_insert _ _)

/-- Where `c` is joined to `a` and not to `d` after the deletion of `b`, the cluster of `d` after
the deletion of `a` and `b` is not joined to `a` after the deletion of `b`. -/
private theorem not_conn_of_mem_cluster {ω : E → Bool} {a b c d : V}
    (hca : G.conn (G.avoid {b} ω) c a) (hcd : ¬G.conn (G.avoid {b} ω) c d) :
    ∀ w ∈ G.cluster (G.avoid {a, b} ω) {d}, ¬G.conn (G.avoid {b} ω) a w := by
  intro w hw haw
  have hdw := conn_avoid_of_mem_cluster
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hw
  exact hcd ((G.conn (G.avoid {b} ω)).trans' ((G.conn (G.avoid {b} ω)).trans' hca haw)
    ((G.conn (G.avoid {b} ω)).symm' hdw))

/-- A hyperedge that is open and meets the cluster of `d` after the deletion of `a` and `b`, and
avoids `b` and `a`, lies in that cluster. -/
private theorem members_subset_cluster_pair {ω : E → Bool} {a b d : V} :
    ∀ e, ω e = true → Disjoint (G.members e) {b, a} →
      ¬Disjoint (G.members e) (G.cluster (G.avoid {a, b} ω) {d}) →
      G.members e ⊆ G.cluster (G.avoid {a, b} ω) {d} := fun e he hd hm =>
  G.members_subset_cluster (G.avoid_eq_true.2 ⟨he, by rwa [Finset.pair_comm] at hd⟩) hm

/-- **Path avoidance on the outer clusters.** For distinct terminals in bond percolation, on
`outerPair` a connection of `a` and `b` avoids the cluster of `{c, d}` after the deletion of `a`
and `b`. -/
theorem IsBond.conn_avoid_cluster_of_mem_outerPair (hG : G.IsBond) {a b c d : V} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) {ω : E → Bool}
    (hω : ω ∈ G.outerPair a b c d) (h : G.conn ω a b) :
    G.conn (G.avoid (G.cluster (G.avoid {a, b} ω) {c, d}) ω) a b := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_outerPair.1 hω
  set C := G.cluster (G.avoid {a, b} ω) {c}
  set D := G.cluster (G.avoid {a, b} ω) {d}
  have ha_mem : a ∈ ({a, b} : Finset V) := Finset.mem_insert_self a {b}
  have hb_mem : b ∈ ({a, b} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hsa : ({a} : Finset V) ⊆ {a, b} := Finset.singleton_subset_iff.2 ha_mem
  have haC : a ∉ C := fun ha => hac (Finset.mem_singleton.1 (mem_of_mem_cluster_avoid ha_mem ha))
  have hbC : b ∉ C := fun hb => hbc (Finset.mem_singleton.1 (mem_of_mem_cluster_avoid hb_mem hb))
  have haD : a ∉ D := fun ha => had (Finset.mem_singleton.1 (mem_of_mem_cluster_avoid ha_mem ha))
  have hbD : b ∉ D := fun hb => hbd (Finset.mem_singleton.1 (mem_of_mem_cluster_avoid hb_mem hb))
  -- `b` is not joined to `C` after the deletion of `a`
  have hC_bd : ∀ w ∈ C, ¬G.conn (G.avoid {a} ω) b w := by
    intro w hw hbw
    have hcw := conn_avoid_of_mem_cluster hsa hw
    exact h3 ((G.conn (G.avoid {a} ω)).trans'
      ((G.conn (G.avoid {a} ω)).symm' ((G.conn (G.avoid {a} ω)).trans' hbw
        ((G.conn (G.avoid {a} ω)).symm' hcw))) h2)
  have hD_bd := not_conn_of_mem_cluster ((G.conn (G.avoid {b} ω)).symm' h1) h4
  have hC_clo : ∀ e, ω e = true → Disjoint (G.members e) {a, b} →
      ¬Disjoint (G.members e) C → G.members e ⊆ C := fun e he hd hm =>
    G.members_subset_cluster (G.avoid_eq_true.2 ⟨he, hd⟩) hm
  have hW_C : ∀ e, ω e = true → ¬Disjoint (G.members e) C →
      G.members e ⊆ insert a C := fun e he hm =>
    members_subset_insert_of_not_conn hG hab haC hbC hC_bd hC_clo he hm
  have hstep1 : G.conn (G.avoid C ω) a b := (conn_avoid_iff_of_boundary hW_C haC hbC).2 h
  have hW_D : ∀ e, G.avoid C ω e = true → ¬Disjoint (G.members e) D →
      G.members e ⊆ insert b D := fun e he hm =>
    members_subset_insert_of_not_conn hG hab.symm hbD haD hD_bd members_subset_cluster_pair
      (G.avoid_eq_true.1 he).1 hm
  have hstep2 : G.conn (G.avoid D (G.avoid C ω)) a b :=
    (conn_avoid_iff_of_boundary hW_D haD hbD).2 hstep1
  have hpair : ({c, d} : Finset V) = {c} ∪ {d} := Finset.insert_eq c {d}
  have hK : G.cluster (G.avoid {a, b} ω) {c, d} = D ∪ C := by
    ext x
    rw [hpair, G.mem_cluster_union, Finset.mem_union]
    exact or_comm
  rw [hK, ← avoid_avoid_eq_union]
  exact hstep2

/-- Locality of the outer cluster for `c = a`: whether `outerPair a b a d` holds is decided by the
hyperedges that meet the cluster of `d` after the deletion of `a` and `b`. -/
theorem IsBond.mem_outerPair_left_of_agree (hG : G.IsBond) {a b d : V} (hab : a ≠ b)
    (had : a ≠ d) (hbd : b ≠ d) {ω ω' : E → Bool}
    (h : ∀ e, ¬Disjoint (G.members e) (G.cluster (G.avoid {a, b} ω) {d}) → ω e = ω' e)
    (hω : ω ∈ G.outerPair a b a d) : ω' ∈ G.outerPair a b a d := by
  obtain ⟨-, h2, h3, h4⟩ := mem_outerPair.1 hω
  have hsw : ∀ e, ¬Disjoint (G.members e) (G.cluster (G.avoid {b, a} ω) {d}) →
      ω e = ω' e := by
    rw [Finset.pair_comm b a]
    exact h
  rw [mem_outerPair]
  refine ⟨(G.conn _).refl' a,
    conn_avoid_of_agree (a := b) (b := a) (c := d) (Finset.mem_singleton_self d) hbd h2 hsw,
    ?_, ?_⟩
  · intro ha
    have hd : a ∈ G.cluster (G.avoid {a} ω') {d} :=
      mem_cluster.2 ⟨d, Finset.mem_singleton_self d, (G.conn _).symm' ha⟩
    exact had (Finset.mem_singleton.1 (mem_of_mem_cluster_avoid (Finset.mem_singleton_self a) hd))
  · intro hda
    exact not_conn_avoid_of_agree hG hab.symm hbd had (Finset.mem_singleton_self d)
      ((G.conn _).refl' a)
      (fun hda' => h4 ((G.conn _).symm' hda')) hsw ((G.conn _).symm' hda)

/-- **Path avoidance for `c = a`.** On `outerPair a b a d` a connection of `a` and `b` avoids the
cluster of `d` after the deletion of `a` and `b`. -/
theorem IsBond.conn_avoid_cluster_of_mem_outerPair_left (hG : G.IsBond) {a b d : V}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) {ω : E → Bool}
    (hω : ω ∈ G.outerPair a b a d)
    (h : G.conn ω a b) : G.conn (G.avoid (G.cluster (G.avoid {a, b} ω) {d}) ω) a b := by
  have h4 := (mem_outerPair.1 hω).2.2.2
  have ha_mem : a ∈ ({a, b} : Finset V) := Finset.mem_insert_self a {b}
  have hb_mem : b ∈ ({a, b} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have haD : a ∉ G.cluster (G.avoid {a, b} ω) {d} := fun ha =>
    had (Finset.mem_singleton.1 (mem_of_mem_cluster_avoid ha_mem ha))
  have hbD : b ∉ G.cluster (G.avoid {a, b} ω) {d} := fun hb =>
    hbd (Finset.mem_singleton.1 (mem_of_mem_cluster_avoid hb_mem hb))
  have hD_bd := not_conn_of_mem_cluster ((G.conn (G.avoid {b} ω)).refl' a) h4
  have hW : ∀ e, ω e = true → ¬Disjoint (G.members e) (G.cluster (G.avoid {a, b} ω) {d}) →
      G.members e ⊆ insert b (G.cluster (G.avoid {a, b} ω) {d}) := fun e he hm =>
    members_subset_insert_of_not_conn hG hab.symm hbD haD hD_bd members_subset_cluster_pair he hm
  exact (conn_avoid_iff_of_boundary hW haD hbD).2 h

end Locality

variable [Finite V]

/-! ### The factorization -/

variable [Fintype E] [DecidableEq E]

/-- The factorization for distinct terminals: the random set is the cluster of `{c, d}` after the
deletion of `a` and `b`. -/
theorem IsBond.bernProb_outerPair_inter_le_of_ne (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    bernProb p (G.outerPair a b c d ∩ {ω | G.conn ω a b}) ≤
      bernProb p {ω | G.conn ω a b} * bernProb p (G.outerPair a b c d) := by
  have := Fintype.ofFinite V
  refine bernProb_inter_conn_le hp (fun ω => G.cluster (G.avoid {a, b} ω) {c, d}) _ a b
    (fun W ω ω' h => ?_) fun ω hω h =>
      hG.conn_avoid_cluster_of_mem_outerPair hab hac had hbc hbd hω h
  have hK := G.dependsOn_cluster_avoid_eq {a, b} {c, d} W fun e he => h e he.2
  refine propext ⟨fun ⟨hW, hQ⟩ => ⟨hK.mp hW, ?_⟩, fun ⟨hW, hQ⟩ => ⟨hK.mpr hW, ?_⟩⟩
  · exact hG.mem_outerPair_of_agree hab hac had hbc hbd (fun e he => h e (hW ▸ he)) hQ
  · exact hG.mem_outerPair_of_agree hab hac had hbc hbd
      (fun e he => (h e (hW ▸ he)).symm) hQ

/-- The factorization for `c = a`: the random set is the cluster of `d` after the deletion of `a`
and `b`. -/
theorem IsBond.bernProb_outerPair_left_inter_le (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    {a b d : V} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    bernProb p (G.outerPair a b a d ∩ {ω | G.conn ω a b}) ≤
      bernProb p {ω | G.conn ω a b} * bernProb p (G.outerPair a b a d) := by
  have := Fintype.ofFinite V
  refine bernProb_inter_conn_le hp (fun ω => G.cluster (G.avoid {a, b} ω) {d}) _ a b
    (fun W ω ω' h => ?_) fun ω hω h =>
      hG.conn_avoid_cluster_of_mem_outerPair_left hab had hbd hω h
  have hK := G.dependsOn_cluster_avoid_eq {a, b} {d} W fun e he => h e he.2
  refine propext ⟨fun ⟨hW, hQ⟩ => ⟨hK.mp hW, ?_⟩, fun ⟨hW, hQ⟩ => ⟨hK.mpr hW, ?_⟩⟩
  · exact hG.mem_outerPair_left_of_agree hab had hbd (fun e he => h e (hW ▸ he)) hQ
  · exact hG.mem_outerPair_left_of_agree hab had hbd (fun e he => (h e (hW ▸ he)).symm) hQ

/-- **The factorization**: in bond percolation, `P(outerPair ∩ A) ≤ P(A) P(outerPair)`. -/
theorem IsBond.bernProb_outerPair_inter_le (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (a b c d : V) :
    bernProb p (G.outerPair a b c d ∩ {ω | G.conn ω a b}) ≤
      bernProb p {ω | G.conn ω a b} * bernProb p (G.outerPair a b c d) := by
  -- the degenerate cases, where `outerPair` is empty, give `0 ≤ 0`
  have hzero : G.outerPair a b c d = ∅ →
      bernProb p (G.outerPair a b c d ∩ {ω | G.conn ω a b}) ≤
        bernProb p {ω | G.conn ω a b} * bernProb p (G.outerPair a b c d) := fun h => by
    simp only [h, Set.empty_inter, bernProb_empty, mul_zero, le_refl]
  by_cases hab : a = b
  · refine hzero (Set.eq_empty_of_forall_notMem fun ω hω => ?_)
    obtain ⟨h1, h2, h3, -⟩ := mem_outerPair.1 hω
    rw [← hab] at h1 h2
    exact h3 (by rw [← conn_avoid_singleton_left.1 h1, ← conn_avoid_singleton_left.1 h2])
  by_cases hcd : c = d
  · refine hzero (Set.eq_empty_of_forall_notMem fun ω hω => ?_)
    exact (mem_outerPair.1 hω).2.2.1 (by rw [hcd])
  by_cases hcb : c = b
  · refine hzero (Set.eq_empty_of_forall_notMem fun ω hω => ?_)
    rw [hcb] at hω
    exact hab (conn_avoid_singleton_left.1 ((G.conn _).symm' (mem_outerPair.1 hω).1)).symm
  by_cases hda : d = a
  · refine hzero (Set.eq_empty_of_forall_notMem fun ω hω => ?_)
    rw [hda] at hω
    exact hab (conn_avoid_singleton_left.1 ((G.conn _).symm' (mem_outerPair.1 hω).2.1))
  by_cases hca : c = a
  · rw [hca]
    by_cases hdb : d = b
    · rw [hdb]
      have hQ : G.outerPair a b a b = Set.univ := Set.eq_univ_of_forall fun ω =>
        mem_outerPair.2 ⟨(G.conn _).refl' a, (G.conn _).refl' b,
          fun h => hab (conn_avoid_singleton_left.1 h),
          fun h => hab (conn_avoid_singleton_left.1 ((G.conn _).symm' h)).symm⟩
      rw [hQ, Set.univ_inter, bernProb_univ p, mul_one]
    · exact hG.bernProb_outerPair_left_inter_le hp hab (Ne.symm hda) (Ne.symm hdb)
  by_cases hdb : d = b
  · rw [hdb, ← outerPair_comm a b c b]
    have hA : {ω | G.conn ω a b} = {ω | G.conn ω b a} :=
      Set.ext fun ω => ⟨fun h => (G.conn ω).symm' h, fun h => (G.conn ω).symm' h⟩
    rw [hA]
    exact hG.bernProb_outerPair_left_inter_le hp (Ne.symm hab) (Ne.symm hcb) (Ne.symm hca)
  · exact hG.bernProb_outerPair_inter_le_of_ne hp hab (Ne.symm hca) (Ne.symm hda)
      (Ne.symm hcb) (Ne.symm hdb)

/-! ### The oriented deletion inequality -/

/-- **Oriented deletion inequality**: in bond percolation,
`P(a ≁ b) P(F→) ≤ P(a ∼ b) P(ac | bd)`. -/
theorem IsBond.orientedDeletion_left (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (a b c d : V) :
    bernProb p {ω | ¬G.conn ω a b} *
        bernProb p ({ω | G.conn ω c d ∧ ¬G.conn (G.avoid {a} ω) c d ∧
          ¬G.conn (G.avoid {b} ω) c d} ∩ {ω | G.conn (G.avoid {b} ω) c a}) ≤
      bernProb p {ω | G.conn ω a b} *
        bernProb p {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} := by
  by_cases hab : a = b
  · subst hab
    rw [G.setOf_not_conn_self, bernProb_empty, zero_mul]
    exact mul_nonneg (bernProb_nonneg hp _) (bernProb_nonneg hp _)
  have hF : {ω | G.conn ω c d ∧ ¬G.conn (G.avoid {a} ω) c d ∧ ¬G.conn (G.avoid {b} ω) c d} ∩
      {ω | G.conn (G.avoid {b} ω) c a} ⊆ G.outerPair a b c d ∩ {ω | G.conn ω a b} :=
    hG.subset_outerPair hab
  -- `P(outerPair) = X + Y` with `X` on `A` and `Y` off `A`, and `X ≤ P(A) (X + Y)` by factorization
  have hdisj : Disjoint (G.outerPair a b c d ∩ {ω | G.conn ω a b})
      (G.outerPair a b c d ∩ {ω | ¬G.conn ω a b}) :=
    Set.disjoint_left.2 fun ω h1 h2 => h2.2 h1.2
  have hQsum : bernProb p (G.outerPair a b c d) =
      bernProb p (G.outerPair a b c d ∩ {ω | G.conn ω a b}) +
        bernProb p (G.outerPair a b c d ∩ {ω | ¬G.conn ω a b}) := by
    rw [← bernProb_union_disjoint p hdisj]
    exact congrArg (bernProb p) (Set.inter_union_compl _ _).symm
  have hx : bernProb p (G.outerPair a b c d ∩ {ω | G.conn ω a b}) ≤
      bernProb p {ω | G.conn ω a b} * (bernProb p (G.outerPair a b c d ∩ {ω | G.conn ω a b}) +
        bernProb p (G.outerPair a b c d ∩ {ω | ¬G.conn ω a b})) := by
    rw [← hQsum]
    exact hG.bernProb_outerPair_inter_le hp a b c d
  rw [mul_add] at hx
  have hcompl : bernProb p {ω | ¬G.conn ω a b} = 1 - bernProb p {ω | G.conn ω a b} :=
    bernProb_compl p {ω | G.conn ω a b}
  calc bernProb p {ω | ¬G.conn ω a b} *
        bernProb p ({ω | G.conn ω c d ∧ ¬G.conn (G.avoid {a} ω) c d ∧
          ¬G.conn (G.avoid {b} ω) c d} ∩ {ω | G.conn (G.avoid {b} ω) c a})
      ≤ bernProb p {ω | ¬G.conn ω a b} * bernProb p (G.outerPair a b c d ∩ {ω | G.conn ω a b}) :=
        mul_le_mul_of_nonneg_left (bernProb_mono hp hF) (bernProb_nonneg hp _)
    _ = (1 - bernProb p {ω | G.conn ω a b}) *
          bernProb p (G.outerPair a b c d ∩ {ω | G.conn ω a b}) := by rw [hcompl]
    _ ≤ bernProb p {ω | G.conn ω a b} *
          bernProb p (G.outerPair a b c d ∩ {ω | ¬G.conn ω a b}) := by
        rw [sub_mul, one_mul]
        linarith
    _ ≤ bernProb p {ω | G.conn ω a b} *
          bernProb p {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} :=
        mul_le_mul_of_nonneg_left (bernProb_mono hp (outerPair_diff_subset a b c d))
          (bernProb_nonneg hp _)

/-- **Unoriented deletion inequality**: in bond percolation, `P(a ≁ b) P(F) ≤ P(a ∼ b) ε`. -/
theorem IsBond.orientedDeletion (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (a b c d : V) :
    bernProb p {ω | ¬G.conn ω a b} *
        bernProb p {ω | G.conn ω c d ∧ ¬G.conn (G.avoid {a} ω) c d ∧
          ¬G.conn (G.avoid {b} ω) c d} ≤
      bernProb p {ω | G.conn ω a b} * bernProb p {ω | IsCrossing (G.conn ω) a b c d} := by
  by_cases hab : a = b
  · subst hab
    rw [G.setOf_not_conn_self, bernProb_empty, zero_mul]
    exact mul_nonneg (bernProb_nonneg hp _) (bernProb_nonneg hp _)
  have hcover : {ω | G.conn ω c d ∧ ¬G.conn (G.avoid {a} ω) c d ∧ ¬G.conn (G.avoid {b} ω) c d} ⊆
      ({ω | G.conn ω c d ∧ ¬G.conn (G.avoid {a} ω) c d ∧ ¬G.conn (G.avoid {b} ω) c d} ∩
          {ω | G.conn (G.avoid {b} ω) c a}) ∪
        ({ω | G.conn ω d c ∧ ¬G.conn (G.avoid {a} ω) d c ∧ ¬G.conn (G.avoid {b} ω) d c} ∩
          {ω | G.conn (G.avoid {b} ω) d a}) := by
    rintro ω ⟨hcd, ha, hb⟩
    rcases hG.conn_avoid_or_conn_avoid hab hcd ha with hca | hda
    · exact Or.inl ⟨⟨hcd, ha, hb⟩, hca⟩
    · exact Or.inr ⟨⟨(G.conn ω).symm' hcd, fun h => ha ((G.conn _).symm' h),
        fun h => hb ((G.conn _).symm' h)⟩, hda⟩
  have hcross : {ω | IsCrossing (G.conn ω) a b c d} =
      {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} ∪
        {ω | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, isCrossing_iff]
    tauto
  have hdisj : Disjoint {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b}
      {ω | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b} := by
    rw [Set.disjoint_left]
    rintro ω ⟨h1a, -, h1c⟩ ⟨-, h2b, -⟩
    exact h1c ((G.conn ω).trans' h1a ((G.conn ω).symm' h2b))
  have hE1 := hG.orientedDeletion_left hp a b c d
  have hE2 := hG.orientedDeletion_left hp a b d c
  have hcover' := (bernProb_mono hp hcover).trans (bernProb_union_le hp _ _)
  rw [hcross, bernProb_union_disjoint p hdisj]
  refine (mul_le_mul_of_nonneg_left hcover' (bernProb_nonneg hp _)).trans ?_
  rw [mul_add, mul_add]
  exact add_le_add hE1 hE2

end Percolation.Network
