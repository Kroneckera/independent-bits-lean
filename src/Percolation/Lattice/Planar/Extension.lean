/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CountableHarris
public import Percolation.Lattice.Planar.Intersection
public import Percolation.Network.Target
public import Percolation.PathComparison.Main

/-!
# Longer crossings by path comparison

Outline: `GUIDE.md` §12.15a.

Let `H_p(W, l)` be the probability of an open crossing of a rectangle of width `W` and height `l`
from left to right. If the squares `2 j × 2 j` are crossed with the probability `s`, a crossing of a
strip of height `2 j` can be prolonged by `j` at the cost of a factor that depends only on `s`:
`H_p(W + j, 2 j) ≥ H_p(W, 2 j) (1 - (1 - s²) ^ (1 / 6))`.

The proof replaces the cluster of the left side by a fixed path. A path from the left side of a
square of side `2 j` to its middle line and the mirror image of this path form a crossing of the
square, so every vertical crossing meets one of them. By Harris' inequality the path is not joined
to the right side with a probability at most `(1 - s²) ^ (1 / 2)`. The comparison of a cluster
with a path (`Network.IsBond.pathComparison`, exponent `1 / 3`) carries this over to the cluster of
the left side of the rectangle, which is contracted to one vertex (`Network.withTarget`).

* `Lattice.measureReal_crossEvent_mul_le`: path comparison for the connections inside a finite set
  of sites of `ℤ^d`.
* `Lattice.measureReal_not_conn_right_le`: the estimate for one path.
* `Lattice.rectCrossProb_mul_le_add`, `Lattice.rectCrossProb_mul_pow_le`: one or more extensions.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory SimpleGraph

namespace Percolation.Lattice

variable {d : ℕ} {S : Set (Site d)}

/-- Finitely many bonds have both ends in a finite set of sites. -/
private theorem exists_finset_bonds_inside (hS : S.Finite) :
    ∃ F : Finset (Bond d), ∀ e, e ∈ F ↔ ((network d).members e : Set (Site d)) ⊆ S := by
  have hfin : {e : Bond d | ((network d).members e : Set (Site d)) ⊆ S}.Finite :=
    (hS.prod (Set.finite_univ (α := Fin d))).subset fun e he => by
      have hmem : e.1 ∈ (network d).members e := by
        rw [members_network]
        exact Finset.mem_insert_self _ _
      exact Set.mem_prod.2 ⟨he (Finset.mem_coe.2 hmem), Set.mem_univ _⟩
  refine ⟨hfin.toFinset, fun e => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- The configuration of the bonds in `F` and of open bonds to the target. -/
private def targetConfig (F : Finset (Bond d)) (L : Finset (Site d)) (ω : Bond d → Bool) :
    F ⊕ L → Bool :=
  Sum.elim (F.restrict ω) fun _ => true

/-- The law of the bonds in `F` together with open bonds to the target. -/
private theorem bernProb_targetConfig (p : unitInterval) (F : Finset (Bond d))
    (L : Finset (Site d)) (A : Set (F ⊕ L → Bool)) :
    bernProb (Sum.elim (fun _ => (p : ℝ)) fun _ => 1) A =
      (law d p).real {ω | targetConfig F L ω ∈ A} := by
  rw [bernProb_sumElim_one, law_def, ← bernMeasure_real_restrict_preimage (fun _ => p) F]
  rfl

/-- A site is joined to the target when it is joined inside `S` to a site of `L`. -/
private theorem conn_target_iff {F : Finset (Bond d)} {L : Finset (Site d)}
    (hF : ∀ e, e ∈ F ↔ ((network d).members e : Set (Site d)) ⊆ S) (ω : Bond d → Bool)
    (x : Site d) :
    ((bondNetwork F).withTarget ((↑) : L → Site d)).conn (targetConfig F L ω) none (some x) ↔
      ∃ u ∈ L, (network d).conn ((network d).inside S ω) u x := by
  constructor
  · intro h
    have h0 := (((bondNetwork F).withTarget ((↑) : L → Site d)).conn (targetConfig F L ω)).symm' h
    obtain ⟨a, -, h'⟩ := Network.conn_withTarget_none_iff.1 h0
    have h2 : (bondNetwork F).conn (F.restrict ω) x a.val := h'
    rw [conn_bondNetwork_restrict hF ω] at h2
    exact ⟨a.val, a.property, ((network d).conn _).symm' h2⟩
  · rintro ⟨u, hu, h⟩
    have h2 : (bondNetwork F).conn (F.restrict ω) x u := by
      rw [conn_bondNetwork_restrict hF ω]
      exact ((network d).conn _).symm' h
    have h3 : ((bondNetwork F).withTarget ((↑) : L → Site d)).conn (targetConfig F L ω)
        (some x) none :=
      Network.conn_withTarget_none_iff.2 ⟨⟨u, hu⟩, rfl, h2⟩
    exact (((bondNetwork F).withTarget ((↑) : L → Site d)).conn (targetConfig F L ω)).symm' h3

/-- Sites that are joined inside `S` are joined in the network with the target. -/
private theorem conn_withTarget_of_conn_inside {F : Finset (Bond d)} {L : Finset (Site d)}
    (hF : ∀ e, e ∈ F ↔ ((network d).members e : Set (Site d)) ⊆ S) {ω : Bond d → Bool}
    {x y : Site d} (h : (network d).conn ((network d).inside S ω) x y) :
    ((bondNetwork F).withTarget ((↑) : L → Site d)).conn (targetConfig F L ω)
      (some x) (some y) := by
  have h2 : (bondNetwork F).conn (F.restrict ω) x y := by
    rw [conn_bondNetwork_restrict hF ω]
    exact h
  exact Network.conn_withTarget_some_iff.2 (Or.inl h2)

/-- An edge between two sites of the network with a target is a lattice edge with ends in `S`. -/
private theorem graph_adj_of_withTarget_adj {F : Finset (Bond d)} {L : Finset (Site d)}
    (hF : ∀ e, e ∈ F ↔ ((network d).members e : Set (Site d)) ⊆ S) {x x' : Site d}
    (hab : (((bondNetwork F).withTarget ((↑) : L → Site d)).openGraph fun _ => true).Adj
      (some x) (some x')) : (graph d).Adj x x' ∧ x' ∈ S := by
  obtain ⟨hne, e, -, hxa, hx'b⟩ := (Network.openGraph_adj _).1 hab
  have hne' : x ≠ x' := fun h => hne (congrArg some h)
  rcases e with e | l
  · have hxa' : some x ∈ ((network d).members e.val).map Function.Embedding.some := hxa
    have hx'b' : some x' ∈ ((network d).members e.val).map Function.Embedding.some := hx'b
    simp only [Finset.mem_map, Function.Embedding.some_apply, Option.some.injEq,
      exists_eq_right] at hxa' hx'b'
    exact ⟨(network d).openGraph_adj.2 ⟨hne', e.val, rfl, hxa', hx'b'⟩,
      (hF e.val).1 e.property hx'b'⟩
  · have hxa' : some x ∈ ({some (l : Site d), none} : Finset (Option (Site d))) := hxa
    have hx'b' : some x' ∈ ({some (l : Site d), none} : Finset (Option (Site d))) := hx'b
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxa' hx'b'
    exact absurd (Option.some.inj ((hxa'.resolve_right (Option.some_ne_none x)).trans
      (hx'b'.resolve_right (Option.some_ne_none x')).symm)) hne'

/-- A walk between sites that avoids the target is a walk of the lattice in `S`. -/
private theorem exists_walk_of_withTarget_walk {F : Finset (Bond d)} {L : Finset (Site d)}
    (hF : ∀ e, e ∈ F ↔ ((network d).members e : Set (Site d)) ⊆ S) {x y : Site d} (hx : x ∈ S)
    (γ : (((bondNetwork F).withTarget ((↑) : L → Site d)).openGraph fun _ => true).Walk
      (some x) (some y)) (hγ : none ∉ γ.support) :
    ∃ γ' : (graph d).Walk x y, ∀ z ∈ γ'.support, z ∈ S ∧ some z ∈ γ.support := by
  generalize hu_eq : some x = u₀ at γ hγ
  generalize hv_eq : some y = v₀ at γ
  induction γ generalizing x y with
  | nil =>
    subst hu_eq
    obtain rfl := Option.some.inj hv_eq
    refine ⟨.nil, fun z hz => ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨hx, Walk.start_mem_support _⟩
  | @cons a b c hab w ih =>
    subst hu_eq
    have hb_ne : b ≠ none := fun h => hγ <| by
      rw [Walk.support_cons, List.mem_cons]
      exact .inr (h ▸ w.start_mem_support)
    obtain ⟨x', rfl⟩ := Option.ne_none_iff_exists'.1 hb_ne
    obtain ⟨hadj, hx'S⟩ := graph_adj_of_withTarget_adj hF hab
    obtain ⟨γ', hγ'⟩ := ih hx'S rfl hv_eq (fun h => hγ (List.mem_cons_of_mem _ h))
    refine ⟨.cons hadj γ', fun z hz => ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨hx, Walk.start_mem_support _⟩
    · exact ⟨(hγ' z hz).1, List.mem_cons_of_mem _ (hγ' z hz).2⟩

/-- A self-avoiding walk from the target to a site leads through a site of `L`. -/
private theorem exists_walk_of_target_walk {F : Finset (Bond d)} {L : Finset (Site d)}
    (hF : ∀ e, e ∈ F ↔ ((network d).members e : Set (Site d)) ⊆ S) (hL : ∀ u ∈ L, u ∈ S)
    {y : Site d}
    (γ : (((bondNetwork F).withTarget ((↑) : L → Site d)).openGraph fun _ => true).Walk
      none (some y)) (hγ : γ.IsPath) :
    ∃ u ∈ L, ∃ γ' : (graph d).Walk u y, ∀ z ∈ γ'.support, z ∈ S ∧ some z ∈ γ.support := by
  cases γ with
  | @cons _ u _ h₀ γ₁ =>
    obtain ⟨hne, e, -, hnone_e, hu_e⟩ := (Network.openGraph_adj _).1 h₀
    rcases e with e | l
    · have hn : none ∈ ((network d).members e.val).map Function.Embedding.some := hnone_e
      obtain ⟨a, -, ha⟩ := Finset.mem_map.1 hn
      exact absurd ha (Option.some_ne_none a)
    · have hu' : u ∈ ({some (l : Site d), none} : Finset (Option (Site d))) := hu_e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      obtain rfl := hu'.resolve_right (fun h => hne h.symm)
      have hnone : none ∉ γ₁.support := (List.nodup_cons.1 hγ.support_nodup).1
      obtain ⟨γ', hγ'⟩ := exists_walk_of_withTarget_walk hF (hL _ l.property) γ₁ hnone
      exact ⟨l.val, l.property, γ', fun z hz =>
        ⟨(hγ' z hz).1, List.mem_cons_of_mem _ (hγ' z hz).2⟩⟩

/-- Along a self-avoiding path from the target to a site of `A`, the probability that no site of the
path is joined to `T` is at most `η`. -/
private theorem bernProb_target_path_le (p : unitInterval) {F : Finset (Bond d)}
    {L : Finset (Site d)} {S A T : Set (Site d)} {T' : Finset (Option (Site d))}
    (hF : ∀ e, e ∈ F ↔ ((network d).members e : Set (Site d)) ⊆ S) (hL : ∀ u ∈ L, u ∈ S)
    (hT' : ∀ t ∈ T, some t ∈ T') {η : ℝ}
    (h : ∀ u ∈ L, ∀ v ∈ A, ∀ γ : (graph d).Walk u v, (∀ z ∈ γ.support, z ∈ S) →
      (law d p).real {ω | ∀ z ∈ γ.support, ∀ t ∈ T, ¬(network d).conn ((network d).inside S ω) z t}
        ≤ η)
    {y : Site d} (hy : y ∈ A)
    (γ : (((bondNetwork F).withTarget ((↑) : L → Site d)).openGraph fun _ => true).Walk
      none (some y))
    (hγ : γ.IsPath) :
    bernProb (Sum.elim (fun _ => (p : ℝ)) fun _ => 1)
      {c | ∀ v ∈ γ.support, ∀ t ∈ T', ¬((bondNetwork F).withTarget ((↑) : L → Site d)).conn c v t}
      ≤ η := by
  obtain ⟨u, hu, γ', hγ'⟩ := exists_walk_of_target_walk hF hL γ hγ
  rw [bernProb_targetConfig]
  refine (measureReal_mono ?_).trans (h u hu y hy γ' fun z hz => (hγ' z hz).1)
  intro ω hω z hz t ht hconn
  exact hω (some z) (hγ' z hz).2 (some t) (hT' t ht) (conn_withTarget_of_conn_inside hF hconn)

/-- The crossing event from `L` to `B` is the event that a site of `B` is joined to the target. -/
private theorem measureReal_crossEvent_eq_bernProb (p : unitInterval) {S L B : Set (Site d)}
    {F : Finset (Bond d)} {Lf Bf : Finset (Site d)}
    (hF : ∀ e, e ∈ F ↔ ((network d).members e : Set (Site d)) ⊆ S)
    (hLf : ∀ u, u ∈ Lf ↔ u ∈ L) (hBf : ∀ x, x ∈ Bf ↔ x ∈ B) :
    (law d p).real (crossEvent S L B) =
      bernProb (Sum.elim (fun _ => (p : ℝ)) fun _ => 1)
        {c | ∃ a ∈ Bf.image some,
          ((bondNetwork F).withTarget ((↑) : Lf → Site d)).conn c none a} := by
  rw [bernProb_targetConfig]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, mem_crossEvent]
  constructor
  · rintro ⟨u, hu, x, hx, hc⟩
    exact ⟨some x, Finset.mem_image.2 ⟨x, (hBf x).2 hx, rfl⟩,
      (conn_target_iff hF ω x).2 ⟨u, (hLf u).2 hu, hc⟩⟩
  · rintro ⟨a, ha, hc⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨u, hu, hc'⟩ := (conn_target_iff hF ω x).1 hc
    exact ⟨u, (hLf u).1 hu, x, (hBf x).1 hx, hc'⟩

/-- If `A ⊆ B ∪ C` and `P(C) ≤ r P(A)`, then `P(A) (1 - r) ≤ P(B)`. -/
private theorem bernProb_mul_one_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℝ}
    (hq : IsBias q)
    {A B C : Set (ι → Bool)} {r : ℝ} (hsub : A ⊆ B ∪ C) (hC : bernProb q C ≤ r * bernProb q A) :
    bernProb q A * (1 - r) ≤ bernProb q B := by
  have h1 := (bernProb_mono hq hsub).trans (bernProb_union_le hq B C)
  have h2 : bernProb q A * r = r * bernProb q A := mul_comm _ _
  rw [mul_sub, mul_one]
  linarith

/-- **Path comparison for crossings.** Let `S` be a finite set of sites with `L ⊆ S`. If every walk
in `S` from `L` to `A` is not joined to `T` inside `S` with a probability at most `η`, then
`P(L ∼ A) (1 - η ^ (1 / 3)) ≤ P(L ∼ T)` for the connections inside `S`. -/
theorem measureReal_crossEvent_mul_le (p : unitInterval) {S L A T : Set (Site d)} (hS : S.Finite)
    (hL : L ⊆ S) (hA : A ⊆ S) (hT : T ⊆ S) {η : ℝ}
    (h : ∀ u ∈ L, ∀ v ∈ A, ∀ γ : (graph d).Walk u v, (∀ z ∈ γ.support, z ∈ S) →
      (law d p).real {ω | ∀ z ∈ γ.support, ∀ t ∈ T,
        ¬(network d).conn ((network d).inside S ω) z t} ≤ η) :
    (law d p).real (crossEvent S L A) * (1 - η ^ (1 / 3 : ℝ)) ≤
      (law d p).real (crossEvent S L T) := by
  obtain ⟨F, hF⟩ := exists_finset_bonds_inside hS
  obtain ⟨Lf, hLf⟩ : ∃ Lf : Finset (Site d), ∀ u, u ∈ Lf ↔ u ∈ L :=
    ⟨(hS.subset hL).toFinset, fun u => Set.Finite.mem_toFinset _⟩
  obtain ⟨Af, hAf⟩ : ∃ Af : Finset (Site d), ∀ x, x ∈ Af ↔ x ∈ A :=
    ⟨(hS.subset hA).toFinset, fun x => Set.Finite.mem_toFinset _⟩
  obtain ⟨Tf, hTf⟩ : ∃ Tf : Finset (Site d), ∀ x, x ∈ Tf ↔ x ∈ T :=
    ⟨(hS.subset hT).toFinset, fun x => Set.Finite.mem_toFinset _⟩
  have hG : ((bondNetwork F).withTarget ((↑) : Lf → Site d)).IsBond :=
    (isBond_bondNetwork F).withTarget
  have hq : IsBias (Sum.elim (fun _ => (p : ℝ)) fun _ => (1 : ℝ) : F ⊕ Lf → ℝ) := by
    rintro (e | l)
    exacts [p.property, ⟨zero_le_one, le_rfl⟩]
  have hpc := hG.pathComparison hq none (Af.image some) (Tf.image some) (η := η) (by
    intro a ha γ hγ _
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    exact bernProb_target_path_le p hF (fun u hu => hL ((hLf u).1 hu))
      (T' := Tf.image some) (fun t ht => Finset.mem_image.2 ⟨t, (hTf t).2 ht, rfl⟩)
      (fun u hu => h u ((hLf u).1 hu)) ((hAf y).1 hy) γ hγ)
  rw [measureReal_crossEvent_eq_bernProb p hF hLf hAf,
    measureReal_crossEvent_eq_bernProb p hF hLf hTf]
  refine bernProb_mul_one_sub_le hq ?_ hpc
  intro ω hω
  by_cases ht : ∃ t ∈ Tf.image some,
      ((bondNetwork F).withTarget ((↑) : Lf → Site d)).conn ω none t
  · exact Set.mem_union_left _ ht
  · exact Set.mem_union_right _ ⟨hω, fun t ht' hc => ht ⟨t, ht', hc⟩⟩

/-- The quantity `1 - H_p(2 j, 2 j) ^ 2` is nonnegative. -/
private theorem one_sub_rectCrossProb_sq_nonneg (p : unitInterval) (j : ℕ) :
    0 ≤ 1 - rectCrossProb p (2 * j) (2 * j) ^ 2 :=
  sub_nonneg.2 (pow_le_one₀ (rectCrossProb_nonneg p _ _) (rectCrossProb_le_one p _ _))

/-- The reflection of `ℤ²` in the vertical line through `(a, 0)`, on the sites. -/
private def reflSite (a : ℤ) : Site 2 ≃ Site 2 :=
  (signedPerm (Equiv.refl (Fin 2)) ![-1, 1]).toEquiv.trans (Equiv.addLeft ![2 * a, 0])

/-- The action of the reflection `reflSite a` on the bonds. -/
private def reflBond (a : ℤ) : Bond 2 ≃ Bond 2 :=
  (signedPermBond (Equiv.refl (Fin 2)) ![-1, 1]).trans
    ((Equiv.addLeft ![2 * a, 0]).prodCongr (.refl (Fin 2)))

/-- The reflection sends `v` to `(2 a - v 0, v 1)`. -/
private theorem reflSite_zero (a : ℤ) (v : Site 2) : reflSite a v 0 = 2 * a - v 0 := by
  simp [reflSite]
  ring

/-- The reflection keeps the second coordinate. -/
private theorem reflSite_one (a : ℤ) (v : Site 2) : reflSite a v 1 = v 1 := by
  simp [reflSite]

/-- The reflection is an involution. -/
private theorem reflSite_involutive (a : ℤ) (v : Site 2) : reflSite a (reflSite a v) = v := by
  ext i
  fin_cases i
  · change reflSite a (reflSite a v) 0 = v 0
    rw [reflSite_zero, reflSite_zero]
    ring
  · change reflSite a (reflSite a v) 1 = v 1
    rw [reflSite_one, reflSite_one]

/-- A site whose first coordinate is `a` is fixed by the reflection in `a`. -/
private theorem reflSite_fix (a : ℤ) {v : Site 2} (hv : v 0 = a) : reflSite a v = v := by
  ext i
  fin_cases i
  · change reflSite a v 0 = v 0
    rw [reflSite_zero, hv]
    ring
  · change reflSite a v 1 = v 1
    rw [reflSite_one]

/-- The reflection carries the ends of a bond to the ends of its image. -/
private theorem reflSite_mem_members (a : ℤ) (e : Bond 2) (v : Site 2) :
    reflSite a v ∈ (network 2).members (reflBond a e) ↔ v ∈ (network 2).members e :=
  (add_mem_members_iff ![2 * a, 0] (signedPermBond (Equiv.refl (Fin 2)) ![-1, 1] e)
    ((signedPerm (Equiv.refl (Fin 2)) ![-1, 1]) v)).trans
    (signedPerm_mem_members (Equiv.refl (Fin 2)) ![-1, 1] e v)

/-- The reflection maps the rectangle `[a - j, a + j] × [0, 2 j]` onto itself. -/
private theorem image_reflSite_planeRect (a : ℤ) (j : ℕ) :
    reflSite a '' planeRect (a - j) 0 (2 * j) (2 * j) = planeRect (a - j) 0 (2 * j) (2 * j) := by
  ext v
  simp only [Set.mem_image, mem_planeRect]
  constructor
  · rintro ⟨u, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    rw [reflSite_zero, reflSite_one]
    omega
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨reflSite a v, ?_, reflSite_involutive a v⟩
    rw [reflSite_zero, reflSite_one]
    omega

/-- The reflection carries the clusters inside the rectangle to the clusters of the image. -/
private theorem conn_inside_reflBond (a : ℤ) (j : ℕ) (ω : Bond 2 → Bool) (z t : Site 2) :
    (network 2).conn ((network 2).inside (planeRect (a - j) 0 (2 * j) (2 * j)) (ω ∘ reflBond a))
        z t ↔
      (network 2).conn ((network 2).inside (planeRect (a - j) 0 (2 * j) (2 * j)) ω)
        (reflSite a z) (reflSite a t) := by
  have h := (network 2).conn_inside_relabel (reflSite a) (reflBond a)
    (reflSite_mem_members a) (planeRect (a - j) 0 (2 * j) (2 * j)) ω z t
  rw [image_reflSite_planeRect] at h
  exact h.symm

/-- The event that no site of the list `U` is joined inside `S` to a site of `T` with `P t`
is measurable. -/
private theorem measurableSet_forall_not_conn (S T : Set (Site 2)) (U : List (Site 2))
    (P : Site 2 → Prop) (f : Site 2 → Site 2) :
    MeasurableSet {ω : Bond 2 → Bool | ∀ z ∈ U, ∀ t ∈ T,
      P t → ¬(network 2).conn ((network 2).inside S ω) (f z) t} := by
  have h : {ω : Bond 2 → Bool | ∀ z ∈ U, ∀ t ∈ T,
      P t → ¬(network 2).conn ((network 2).inside S ω) (f z) t} =
      ⋂ z ∈ {z | z ∈ U}, ⋂ t ∈ T,
        {ω | P t → ¬(network 2).conn ((network 2).inside S ω) (f z) t} := by
    ext ω
    simp
  rw [h]
  refine MeasurableSet.biInter (Set.to_countable _) fun z _ =>
    MeasurableSet.biInter (Set.to_countable T) fun t _ => ?_
  by_cases hP : P t
  · have e : {ω : Bond 2 → Bool | P t →
        ¬(network 2).conn ((network 2).inside S ω) (f z) t} =
        {ω | ¬(network 2).conn ((network 2).inside S ω) (f z) t} := by
      ext ω
      simp [hP]
    rw [e]
    exact ((network 2).measurableSet_setOf_conn_inside S (f z) t).compl
  · simp [hP]

/-- The event that no site of `U` is joined inside `S`, after a map `f`, to a site of `T` with the
property `P` is decreasing. -/
private theorem isLowerSet_forall_not_conn (S T : Set (Site 2)) (U : List (Site 2))
    (P : Site 2 → Prop) (f : Site 2 → Site 2) :
    IsLowerSet {ω : Bond 2 → Bool | ∀ z ∈ U, ∀ t ∈ T,
      P t → ¬(network 2).conn ((network 2).inside S ω) (f z) t} := by
  intro ω ω' hle h z hz t ht hP hc
  exact h z hz t ht hP ((network 2).conn_mono ((network 2).inside_mono S hle) hc)

/-- The reflection of the bonds preserves the law of percolation. -/
private theorem measureReal_preimage_reflBond (p : unitInterval) (a : ℤ)
    {E : Set (Bond 2 → Bool)} (hE : MeasurableSet E) :
    (law 2 p).real ((fun ω : Bond 2 → Bool => ω ∘ reflBond a) ⁻¹' E) = (law 2 p).real E :=
  (measurePreserving_bernMeasure_comp (fun _ : Bond 2 => p)
    (reflBond a).injective).measureReal_preimage hE.nullMeasurableSet

/-- The reflection of `ℤ²` as a graph homomorphism. -/
private def reflHom (a : ℤ) : (graph 2) →g (graph 2) where
  toFun := reflSite a
  map_rel' := fun {x y} h => by
    rw [graph_two_adj_iff] at h ⊢
    simp only [reflSite_zero, reflSite_one]
    omega

/-- The graph homomorphism `reflHom a` acts as `reflSite a`. -/
private theorem reflHom_apply (a : ℤ) (v : Site 2) : reflHom a v = reflSite a v := rfl

/-- A walk from `u` to a site of first coordinate `a` extends by its reflection to a walk from `u`
to the reflection of `u`, whose sites lie on the walk or on its reflection. -/
private theorem exists_mirror_cat_walk (a : ℤ) {u v : Site 2} (γ : (graph 2).Walk u v)
    (hv : v 0 = a) : ∃ w : (graph 2).Walk u (reflSite a u),
      ∀ z ∈ w.support, z ∈ γ.support ∨ ∃ y ∈ γ.support, reflSite a y = z := by
  have hfix : reflHom a v = v := by rw [reflHom_apply]; exact reflSite_fix a hv
  refine ⟨γ.append ((γ.map (reflHom a)).reverse.copy hfix (reflHom_apply a u)),
    fun z hz => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_copy, Walk.support_reverse, Walk.support_map,
    List.mem_reverse, List.mem_map] at hz
  rcases hz with hz | ⟨y, hy, hyz⟩
  · exact Or.inl hz
  · exact Or.inr ⟨y, hy, hyz⟩

/-- An open horizontal and an open vertical crossing of the rectangle `[a - j, a + j] × [0, 2 j]`
exclude one of the two events of the walk `γ` and of its reflection. -/
private theorem not_mem_reflect_pair (ω : Bond 2 → Bool) (a : ℤ) (j : ℕ) {u v : Site 2}
    (γ : (graph 2).Walk u v) (hu : u 0 = a - j) (hv : v 0 = a)
    (hγ : ∀ z ∈ γ.support, z ∈ planeRect (a - j) 0 j (2 * j))
    (hH : ω ∈ planeHorizCross (a - j) 0 (2 * j) (2 * j))
    (hV : ω ∈ planeVertCross (a - j) 0 (2 * j) (2 * j)) :
    ¬ ((∀ z ∈ γ.support, ∀ t ∈ planeRect (a - j) 0 (2 * j) (2 * j), t 0 = a + j →
        ¬(network 2).conn ((network 2).inside (planeRect (a - j) 0 (2 * j) (2 * j)) ω) z t) ∧
      (∀ z ∈ γ.support, ∀ t ∈ planeRect (a - j) 0 (2 * j) (2 * j), t 0 = a - j →
        ¬(network 2).conn ((network 2).inside (planeRect (a - j) 0 (2 * j) (2 * j)) ω)
          (reflSite a z) t)) := by
  rintro ⟨hR, hL⟩
  obtain ⟨uH, vH, wH, huH, hvH, hwH, hoH⟩ := mem_planeHorizCross_iff.1 hH
  obtain ⟨uV, vV, wV, huV, hvV, hwV, hoV⟩ := mem_planeVertCross_iff.1 hV
  have hrow : ∀ z ∈ wH.support, (0 : ℤ) ≤ z 1 ∧ z 1 ≤ 2 * (j : ℤ) := fun z hz => by
    have := hwH z hz
    rw [mem_planeRect] at this
    omega
  have hcol : ∀ z ∈ wV.support, (a - j : ℤ) ≤ z 0 ∧ z 0 ≤ a + j := fun z hz => by
    have := hwV z hz
    rw [mem_planeRect] at this
    omega
  obtain ⟨m, hmH, hmV⟩ := exists_mem_inter_of_horiz_vert_walk (a := (a : ℤ) - j)
    (b := (a : ℤ) + j) (c := 0) (d := 2 * (j : ℤ)) wH (by omega) (by omega) hrow wV
    (by omega) (by omega) hcol
  obtain ⟨wc, hwc⟩ := exists_mirror_cat_walk a γ hv
  have hcat_rows : ∀ z ∈ wc.support, (0 : ℤ) ≤ z 1 ∧ z 1 ≤ 2 * (j : ℤ) := by
    intro z hz
    rcases hwc z hz with h | ⟨y, hy, rfl⟩
    · have := hγ z h
      rw [mem_planeRect] at this
      omega
    · have := hγ y hy
      rw [mem_planeRect] at this
      rw [reflSite_one]
      omega
  obtain ⟨z, hzc, hzV⟩ := exists_mem_inter_of_horiz_vert_walk (a := (a : ℤ) - j)
    (b := (a : ℤ) + j) (c := 0) (d := 2 * (j : ℤ)) wc (by omega)
    (by rw [reflSite_zero]; omega) hcat_rows wV (by omega) (by omega) hcol
  have hQvH : vH ∈ planeRect (a - j) 0 (2 * j) (2 * j) := hwH vH wH.end_mem_support
  have hQuH : uH ∈ planeRect (a - j) 0 (2 * j) (2 * j) := hwH uH wH.start_mem_support
  have hc1 := hoH.conn_inside_of_mem hwH hmH
  have hc2 := hoH.conn_inside hwH
  have hc3 := hoV.conn_inside_of_mem hwV hmV
  have hc4 := hoV.conn_inside_of_mem hwV hzV
  have hzm := ((network 2).conn _).trans' (((network 2).conn _).symm' hc4) hc3
  have hmuH := ((network 2).conn _).symm' hc1
  have hmvH := ((network 2).conn _).trans' hmuH hc2
  rcases hwc z hzc with hzγ | ⟨y, hyγ, rfl⟩
  · exact hR z hzγ vH hQvH (by omega) (((network 2).conn _).trans' hzm hmvH)
  · exact hL y hyγ uH hQuH huH (((network 2).conn _).trans' hzm hmuH)

/-- A square is crossed in both directions with a probability at least `H_p(2 j, 2 j) ^ 2`, by
Harris' inequality. -/
private theorem rectCrossProb_sq_le_measureReal_inter (p : unitInterval) (a : ℤ) (j : ℕ) :
    rectCrossProb p (2 * j) (2 * j) ^ 2 ≤
      (law 2 p).real (planeHorizCross (a - j) 0 (2 * j) (2 * j) ∩
        planeVertCross (a - j) 0 (2 * j) (2 * j)) := by
  have h : (law 2 p).real (planeHorizCross (a - j) 0 (2 * j) (2 * j)) *
      (law 2 p).real (planeVertCross (a - j) 0 (2 * j) (2 * j)) ≤
      (law 2 p).real (planeHorizCross (a - j) 0 (2 * j) (2 * j) ∩
        planeVertCross (a - j) 0 (2 * j) (2 * j)) :=
    mul_le_bernMeasure_inter (fun _ => p) (isUpperSet_crossEvent _ _ _)
      (isUpperSet_crossEvent _ _ _) (measurableSet_crossEvent _ _ _)
      (measurableSet_crossEvent _ _ _)
  rwa [measureReal_planeHorizCross p (a - j) 0 (2 * j) (2 * j),
    measureReal_planeVertCross p (a - j) 0 (2 * j) (2 * j), ← sq] at h

/-- A walk from the left side to the vertical axis of the square `[a - j, a + j] × [0, 2 j]` is not
joined to the right side with a probability at most `(1 - H_p(2 j, 2 j) ²) ^ (1 / 2)`: together
with its reflection it meets every vertical crossing. -/
theorem measureReal_not_conn_right_le (p : unitInterval) (a : ℤ) (j : ℕ) {u v : Site 2}
    (γ : (graph 2).Walk u v) (hu : u 0 = a - j) (hv : v 0 = a)
    (hγ : ∀ z ∈ γ.support, z ∈ planeRect (a - j) 0 j (2 * j)) :
    (law 2 p).real {ω | ∀ z ∈ γ.support, ∀ t ∈ planeRect (a - j) 0 (2 * j) (2 * j),
      t 0 = a + j → ¬(network 2).conn
        ((network 2).inside (planeRect (a - j) 0 (2 * j) (2 * j)) ω) z t} ≤
      (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 2 : ℝ) := by
  set E : Set (Bond 2 → Bool) := {ω | ∀ z ∈ γ.support,
    ∀ t ∈ planeRect (a - j) 0 (2 * j) (2 * j), t 0 = a + j →
      ¬(network 2).conn ((network 2).inside (planeRect (a - j) 0 (2 * j) (2 * j)) ω) z t}
    with hE
  set F : Set (Bond 2 → Bool) := {ω | ∀ z ∈ γ.support,
    ∀ t ∈ planeRect (a - j) 0 (2 * j) (2 * j), t 0 = a - j →
      ¬(network 2).conn ((network 2).inside (planeRect (a - j) 0 (2 * j) (2 * j)) ω)
        (reflSite a z) t} with hF
  have hρQ : ∀ t ∈ planeRect (a - j) 0 (2 * j) (2 * j),
      reflSite a t ∈ planeRect (a - j) 0 (2 * j) (2 * j) := fun t ht => by
    have := Set.mem_image_of_mem (reflSite a) ht
    rwa [image_reflSite_planeRect] at this
  have hEm : MeasurableSet E :=
    measurableSet_forall_not_conn _ _ γ.support (fun t => t 0 = a + j) id
  have hFm : MeasurableSet F :=
    measurableSet_forall_not_conn _ _ γ.support (fun t => t 0 = a - j) (reflSite a)
  have hEl : IsLowerSet E :=
    isLowerSet_forall_not_conn _ _ γ.support (fun t => t 0 = a + j) id
  have hFl : IsLowerSet F :=
    isLowerSet_forall_not_conn _ _ γ.support (fun t => t 0 = a - j) (reflSite a)
  have hmir : F = (fun ω : Bond 2 → Bool => ω ∘ reflBond a) ⁻¹' E := by
    ext ω
    constructor
    · intro hF' z hz t ht ht0 hc
      exact hF' z hz (reflSite a t) (hρQ t ht) (by rw [reflSite_zero]; omega)
        ((conn_inside_reflBond a j ω z t).1 hc)
    · intro hE' z hz t ht ht0 hc
      exact hE' z hz (reflSite a t) (hρQ t ht) (by rw [reflSite_zero]; omega)
        ((conn_inside_reflBond a j ω z (reflSite a t)).2
          (by rw [reflSite_involutive]; exact hc))
  have hFE : (law 2 p).real F = (law 2 p).real E := by
    rw [hmir]
    exact measureReal_preimage_reflBond p a hEm
  have hHarris : (law 2 p).real E * (law 2 p).real F ≤ (law 2 p).real (E ∩ F) :=
    mul_le_bernMeasure_inter_of_isLowerSet (fun _ => p) hEl hFl hEm hFm
  have hHVm : MeasurableSet (planeHorizCross (a - j) 0 (2 * j) (2 * j) ∩
      planeVertCross (a - j) 0 (2 * j) (2 * j)) :=
    (measurableSet_crossEvent _ _ _).inter (measurableSet_crossEvent _ _ _)
  have hcompl : (law 2 p).real (E ∩ F) ≤
      1 - (law 2 p).real (planeHorizCross (a - j) 0 (2 * j) (2 * j) ∩
        planeVertCross (a - j) 0 (2 * j) (2 * j)) := by
    have h1 : (law 2 p).real (E ∩ F) ≤ (law 2 p).real
        (planeHorizCross (a - j) 0 (2 * j) (2 * j) ∩
          planeVertCross (a - j) 0 (2 * j) (2 * j))ᶜ :=
      measureReal_mono (by
        intro ω hω hHV
        exact not_mem_reflect_pair ω a j γ hu hv hγ hHV.1 hHV.2 ⟨hω.1, hω.2⟩)
    rwa [measureReal_compl hHVm, probReal_univ] at h1
  have hsq : (law 2 p).real E ^ 2 ≤ 1 - rectCrossProb p (2 * j) (2 * j) ^ 2 := by
    calc (law 2 p).real E ^ 2 = (law 2 p).real E * (law 2 p).real E := sq _
      _ ≤ (law 2 p).real E * (law 2 p).real F :=
          mul_le_mul_of_nonneg_left (le_of_eq hFE.symm) measureReal_nonneg
      _ ≤ (law 2 p).real (E ∩ F) := hHarris
      _ ≤ _ := hcompl
      _ ≤ 1 - rectCrossProb p (2 * j) (2 * j) ^ 2 :=
          sub_le_sub_left (rectCrossProb_sq_le_measureReal_inter p a j) 1
  rw [← Real.sqrt_eq_rpow]
  exact (Real.le_sqrt measureReal_nonneg (one_sub_rectCrossProb_sq_nonneg p j)).2 hsq

/-- The extension factor `1 - (1 - H_p(2 j, 2 j) ^ 2) ^ (1 / 6)` is nonnegative. -/
private theorem extension_factor_nonneg (p : unitInterval) (j : ℕ) :
    0 ≤ 1 - (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ) := by
  have h2 : (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ) ≤ 1 :=
    Real.rpow_le_one (one_sub_rectCrossProb_sq_nonneg p j) (sub_le_self _ (sq_nonneg _))
      (by norm_num)
  linarith

/-- The exponents `1 / 2` and `1 / 3` of the path comparison combine to `1 / 6`. -/
private theorem rpow_extension_eq (p : unitInterval) (j : ℕ) :
    ((1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 2 : ℝ)) ^ (1 / 3 : ℝ) =
      (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ) := by
  rw [← Real.rpow_mul (one_sub_rectCrossProb_sq_nonneg p j)]
  norm_num

/-- A walk from the left side of `[0, W + j] × [0, 2 j]` to its column `W` is not joined to the
right side inside the rectangle with a probability at most `(1 - H_p(2 j, 2 j) ^ 2) ^ (1 / 2)`. -/
private theorem measureReal_walk_right_le (p : unitInterval) {j W : ℕ} (hW : j ≤ W)
    {u v : Site 2}
    (γ : (graph 2).Walk u v) (hu : u 0 = 0) (hv : v 0 = W)
    (hγ : ∀ z ∈ γ.support, z ∈ planeRect 0 0 (W + j) (2 * j)) :
    (law 2 p).real {ω | ∀ z ∈ γ.support, ∀ t ∈ {v ∈ planeRect 0 0 (W + j) (2 * j) |
        v 0 = ((W + j : ℕ) : ℤ)},
      ¬(network 2).conn ((network 2).inside (planeRect 0 0 (W + j) (2 * j)) ω) z t} ≤
      (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 2 : ℝ) := by
  have hadj : ∀ a b : Site 2, (graph 2).Adj a b → b 0 ≤ a 0 + 1 := by
    intro a b h
    rcases graph_two_adj_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      omega
  have hjW : (j : ℤ) ≤ W := by exact_mod_cast hW
  obtain ⟨u', v', w', hu', hv', hsub, -⟩ :=
    SimpleGraph.Walk.exists_subwalk_between (f := fun z : Site 2 => z 0) hadj
      (show (W : ℤ) - j ≤ W by omega) γ (show u 0 ≤ (W : ℤ) - j by omega)
      (show (W : ℤ) ≤ v 0 by omega)
  have hu'0 : u' 0 = (W : ℤ) - j := hu'
  have hv'0 : v' 0 = W := hv'
  have hsec := measureReal_not_conn_right_le p (W : ℤ) j w' hu'0 hv'0 fun z hz => by
    obtain ⟨hzγ, h1, h2⟩ := hsub z hz
    have h1' : (W : ℤ) - j ≤ z 0 := h1
    have h2' : z 0 ≤ (W : ℤ) := h2
    have hz' := hγ z hzγ
    rw [mem_planeRect] at hz' ⊢
    omega
  have hQS : planeRect ((W : ℤ) - j) 0 (2 * j) (2 * j) ⊆ planeRect 0 0 (W + j) (2 * j) := by
    intro x hx
    rw [mem_planeRect] at hx ⊢
    omega
  refine le_trans (measureReal_mono ?_) hsec
  intro ω hω z hz t ht ht0 hc
  have htS : t ∈ planeRect 0 0 (W + j) (2 * j) := hQS ht
  exact hω z (hsub z hz).1 t ⟨htS, by rw [Nat.cast_add]; exact ht0⟩
    ((network 2).conn_mono ((network 2).inside_mono_left hQS ω) hc)

/-- **Extension of a crossing** by path comparison: with `s = H_p(2 j, 2 j)`,
`H_p(W, 2 j) (1 - (1 - s²) ^ (1 / 6)) ≤ H_p(W + j, 2 j)`. -/
theorem rectCrossProb_mul_le_add (p : unitInterval) {j W : ℕ} (hW : j ≤ W) :
    rectCrossProb p W (2 * j) *
        (1 - (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ)) ≤
      rectCrossProb p (W + j) (2 * j) := by
  have hQW : planeRect 0 0 W (2 * j) ⊆ planeRect 0 0 (W + j) (2 * j) := by
    intro x hx
    rw [mem_planeRect] at hx ⊢
    omega
  have hmain := measureReal_crossEvent_mul_le (d := 2) p
    (S := planeRect 0 0 (W + j) (2 * j)) (L := {v ∈ planeRect 0 0 (W + j) (2 * j) | v 0 = 0})
    (A := {v ∈ planeRect 0 0 (W + j) (2 * j) | v 0 = (W : ℤ)})
    (T := {v ∈ planeRect 0 0 (W + j) (2 * j) | v 0 = ((W + j : ℕ) : ℤ)})
    (finite_planeRect 0 0 (W + j) (2 * j))
    (fun _ hv => hv.1) (fun _ hv => hv.1) (fun _ hv => hv.1)
    (η := (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 2 : ℝ))
    (fun _ hu _ hv _ hγ => measureReal_walk_right_le p hW _ hu.2 hv.2 hγ)
  rw [rpow_extension_eq p j] at hmain
  have hT : (law 2 p).real (crossEvent (planeRect 0 0 (W + j) (2 * j))
      {v ∈ planeRect 0 0 (W + j) (2 * j) | v 0 = 0}
      {v ∈ planeRect 0 0 (W + j) (2 * j) | v 0 = ((W + j : ℕ) : ℤ)}) =
      rectCrossProb p (W + j) (2 * j) := by
    simp only [rectCrossProb_def, planeHorizCross, zero_add]
  have hA : rectCrossProb p W (2 * j) ≤ (law 2 p).real (crossEvent
      (planeRect 0 0 (W + j) (2 * j)) {v ∈ planeRect 0 0 (W + j) (2 * j) | v 0 = 0}
      {v ∈ planeRect 0 0 (W + j) (2 * j) | v 0 = (W : ℤ)}) := by
    rw [rectCrossProb_def]
    refine measureReal_mono ?_
    rintro ω ⟨u, hu, v, hv, hc⟩
    refine (mem_crossEvent).2 ⟨u, ⟨hQW hu.1, hu.2⟩, v,
      ⟨hQW hv.1, hv.2.trans (zero_add _)⟩,
      (network 2).conn_mono ((network 2).inside_mono_left hQW ω) hc⟩
  calc rectCrossProb p W (2 * j) *
        (1 - (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ))
      ≤ _ := mul_le_mul_of_nonneg_right hA (extension_factor_nonneg p j)
    _ ≤ _ := hmain
    _ = rectCrossProb p (W + j) (2 * j) := hT

/-- The extension of a square by `m` steps. -/
theorem rectCrossProb_mul_pow_le (p : unitInterval) (j m : ℕ) :
    rectCrossProb p (2 * j) (2 * j) *
        (1 - (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ)) ^ m ≤
      rectCrossProb p ((2 + m) * j) (2 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := rectCrossProb_mul_le_add p (W := (2 + m) * j)
      (Nat.le_mul_of_pos_left j (by omega))
    have heq : (2 + m) * j + j = (2 + (m + 1)) * j := by ring
    rw [heq] at hstep
    calc rectCrossProb p (2 * j) (2 * j) *
          (1 - (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ)) ^ (m + 1)
        = (rectCrossProb p (2 * j) (2 * j) *
            (1 - (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ)) ^ m) *
            (1 - (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ)) := by
          rw [pow_succ, mul_assoc]
      _ ≤ rectCrossProb p ((2 + m) * j) (2 * j) *
            (1 - (1 - rectCrossProb p (2 * j) (2 * j) ^ 2) ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_right ih (extension_factor_nonneg p j)
      _ ≤ rectCrossProb p ((2 + (m + 1)) * j) (2 * j) := hstep

end Percolation.Lattice
