/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.ReverseHarris.Local
public import Percolation.ThreePoint.ReverseHarris.Potential

/-!
# The reverse Harris inequality for many far terminals

Outline: `GUIDE.md` §7.2.

Let `x` be a root and `S` a set of far terminals in a bond network, `Y` the event that `x` is
joined to `S`, and `U` the event that the vertices of `S` are pairwise disconnected. Then
`P(Y) P(U) ≤ 4 P(Y ∩ U)` (`Network.reverseHarrisMany`).

The proof shows `D ≥ u Φ(y)` with `y = P(Y)`, `u = P(U)`, `D = P(Y ∩ U)`, and the potential
`Φ(y) = 1 / 2 - 1 / (2 - log (1 - y))`, `Φ(1) = 1 / 2` (`reverseHarrisPotential`), by induction over
the edges at the root (`Network.reachSepProb_ge`). Along an edge `{x, w}`:

* **Local inequality** (`Network.reverseHarris_local` in `ThreePoint/ReverseHarris/Local`):
  `(u₀ - u₁) (1 - y₀) ≤ D₀ (y₁ - y₀)`, where `0` and `1` mark the erased and the contracted edge.
* **Scalar step** (`reverseHarris_step` in `ThreePoint/ReverseHarris/Potential`): the probability
  `u - D` decreases along the edge as well, so `-u' (1 - y) ≤ D y'` along the whole edge, and the
  differential equation `(1 - y) Φ'' = 2 Φ Φ'` makes `f = D - u Φ(y)` concave where it is
  negative.

Finally `y ≤ 4 Φ(y)` (`le_four_mul_reverseHarrisPotential`).
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

namespace Network

variable {V E ι : Type*} [Fintype E] [DecidableEq E] (G : Network V E) (t : Option ι → V)
  {p : E → ℝ}

/-! ### One edge at the root, and no edge at the root -/

section Edge

variable [DecidableEq V]

/-- That the root is joined to no far terminal is a decreasing property of the partition. -/
private theorem isLowerSet_noRoot : IsLowerSet {π : Setoid (Option ι) | ∀ j, ¬π none (some j)} :=
  fun _ _ hle h j hj => h j (hle hj)

/-- That the far terminals are separated is a decreasing property of the partition. -/
private theorem isLowerSet_farSep :
    IsLowerSet {π : Setoid (Option ι) | ∀ j k, π (some j) (some k) → j = k} :=
  fun _ _ hle h j k hjk => h j k (hle hjk)

omit [DecidableEq V] in
/-- The probability that the root is joined to a far terminal, as one minus the probability that
it is joined to none, on the terminal partition. -/
private theorem reachProb_eq_one_sub_partition (H : Network V E) (s : Option ι → V) (q : E → ℝ) :
    H.reachProb s q = 1 - bernProb q
      {ω | H.termPartition s ω ∈ {π : Setoid (Option ι) | ∀ j, ¬π none (some j)}} := by
  unfold reachProb
  rw [← bernProb_compl]
  congr 1
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, termPartition_apply, not_forall, not_not]

/-- **One edge at the root.** The three probabilities are affine in the probability of the
edge `e = {t none, w}`; contraction separates fewer far terminals and joins the root more often,
and the probability `u - D` decreases. -/
theorem reverseHarris_edge {e : E} {w : V} (he : G.members e = {t none, w}) (hp : IsBias p) :
    let G₁ := (G.erase e).map (contractTo (t none) w)
    let t₁ := contractTo (t none) w ∘ t
    G.reachProb t p = (1 - p e) * (G.erase e).reachProb t p + p e * G₁.reachProb t₁ p ∧
    G.farSepProb t p = (1 - p e) * (G.erase e).farSepProb t p + p e * G₁.farSepProb t₁ p ∧
    G.reachSepProb t p =
      (1 - p e) * (G.erase e).reachSepProb t p + p e * G₁.reachSepProb t₁ p ∧
    (G.erase e).reachProb t p ≤ G₁.reachProb t₁ p ∧
    G₁.farSepProb t₁ p ≤ (G.erase e).farSepProb t p ∧
    G₁.farSepProb t₁ p - G₁.reachSepProb t₁ p ≤
      (G.erase e).farSepProb t p - (G.erase e).reachSepProb t p := by
  intro G₁ t₁
  refine ⟨G.bernProb_termPartition_mem he t p {π | ∃ j, π none (some j)},
    G.bernProb_termPartition_mem he t p {π | ∀ j k, π (some j) (some k) → j = k},
    G.bernProb_termPartition_mem he t p
      ({π | ∃ j, π none (some j)} ∩ {π | ∀ j k, π (some j) (some k) → j = k}), ?_, ?_, ?_⟩
  · have hc : bernProb p {ω | G₁.termPartition t₁ ω ∈
          {π : Setoid (Option ι) | ∀ j, ¬π none (some j)}} ≤
        bernProb p {ω | (G.erase e).termPartition t ω ∈
          {π : Setoid (Option ι) | ∀ j, ¬π none (some j)}} :=
      (G.erase e).bernProb_map_contractTo_le (t none) w t hp isLowerSet_noRoot
    have h1 := (G.erase e).reachProb_eq_one_sub_partition t p
    have h2 := reachProb_eq_one_sub_partition G₁ t₁ p
    linarith
  · exact (G.erase e).bernProb_map_contractTo_le (t none) w t hp isLowerSet_farSep
  · rw [G₁.farSepProb_sub_reachSepProb t₁, (G.erase e).farSepProb_sub_reachSepProb t]
    exact (G.erase e).bernProb_map_contractTo_le (t none) w t hp
      (isLowerSet_noRoot.inter isLowerSet_farSep)

omit [DecidableEq V] in
/-- **The base of the induction.** If no edge joins the root to another vertex, then either a far
terminal sits at the root, and `y = 1`, `D = u`, or none does, and `y = D = 0`. -/
theorem reverseHarris_base (hx : ∀ e, t none ∈ G.members e → G.members e = {t none}) :
    ((∃ j, t (some j) = t none) → G.reachProb t p = 1 ∧ G.reachSepProb t p = G.farSepProb t p) ∧
      ((∀ j, t (some j) ≠ t none) → G.reachProb t p = 0 ∧ G.reachSepProb t p = 0) := by
  have hc : ∀ ω j, G.conn ω (t none) (t (some j)) ↔ t none = t (some j) :=
    fun ω j => G.conn_iff_eq_of_forall_members hx ω
  refine ⟨fun ⟨j, hj⟩ => ?_, fun hne => ?_⟩
  · have hall : ∀ ω, ∃ k, G.conn ω (t none) (t (some k)) :=
      fun ω => ⟨j, (hc ω j).2 hj.symm⟩
    have hreach : {ω | ∃ k, G.conn ω (t none) (t (some k))} = Set.univ :=
      Set.eq_univ_of_forall hall
    have hsep : {ω | (∃ k, G.conn ω (t none) (t (some k))) ∧
        ∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b} =
        {ω | ∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h => h.2, fun h => ⟨hall ω, h⟩⟩
    unfold reachProb reachSepProb farSepProb
    rw [hreach, hsep, bernProb_univ]
    exact ⟨rfl, rfl⟩
  · have hempty : {ω | ∃ k, G.conn ω (t none) (t (some k))} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h => h.elim fun k hk => hne k ((hc ω k).1 hk).symm
    have hempty2 : {ω | (∃ k, G.conn ω (t none) (t (some k))) ∧
        ∀ a b, G.conn ω (t (some a)) (t (some b)) → a = b} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω h => h.1.elim fun k hk => hne k ((hc ω k).1 hk).symm
    unfold reachProb reachSepProb
    rw [hempty, hempty2, bernProb_empty]
    exact ⟨rfl, rfl⟩

end Edge

/-! ### The induction -/

/-- **The potential bound** `u Φ(y) ≤ D` in a bond network. -/
theorem reachSepProb_ge [Finite V] [Finite ι]
    (hp : IsBias p) {G : Network V E} (hG : G.IsBond) (t : Option ι → V) :
    G.farSepProb t p * reverseHarrisPotential (G.reachProb t p) ≤ G.reachSepProb t p := by
  classical
  refine IsBond.induction_at none (P := fun G t => G.farSepProb t p *
    reverseHarrisPotential (G.reachProb t p) ≤ G.reachSepProb t p) ?_ ?_ hG t
  · intro G t _ hx
    by_cases hS : ∃ j, t (some j) = t none
    · obtain ⟨hy, hD⟩ := (G.reverseHarris_base t hx).1 hS
      rw [hy, hD, reverseHarrisPotential_one]
      have h0 : 0 ≤ G.farSepProb t p := bernProb_nonneg hp _
      linarith
    · push Not at hS
      obtain ⟨hy, hD⟩ := (G.reverseHarris_base t hx).2 hS
      rw [hy, hD, reverseHarrisPotential_zero, mul_zero]
  · intro G t e w _ _ he h₀ h₁
    obtain ⟨hy, hu, hD, hy₀₁, -, ho₀₁⟩ := G.reverseHarris_edge t he hp
    rw [hy, hu, hD]
    exact reverseHarris_step (hp e).1 (hp e).2 (bernProb_nonneg hp _) hy₀₁ (bernProb_le_one hp _)
      ho₀₁ ((G.erase e).reverseHarris_local t hp w) h₀ h₁

/-- **Reverse Harris inequality for any number of far terminals**, with the constant `4`. -/
theorem reverseHarrisMany [Finite V] (hG : G.IsBond) (hp : IsBias p) (x : V) (S : Finset V) :
    bernProb p {ω | ∃ v ∈ S, G.conn ω x v} *
        bernProb p {ω | (S : Set V).Pairwise fun v w => ¬G.conn ω v w} ≤
      4 * bernProb p {ω | (∃ v ∈ S, G.conn ω x v) ∧
        (S : Set V).Pairwise fun v w => ¬G.conn ω v w} := by
  classical
  have := Fintype.ofFinite V
  let t : Option S → V := fun o => o.elim x Subtype.val
  have hsep : ∀ ω, (∀ j k : S, G.conn ω (t (some j)) (t (some k)) → j = k) ↔
      (S : Set V).Pairwise fun v w => ¬G.conn ω v w :=
    fun ω => ⟨fun h v hv w hw hvw hc => hvw (congrArg Subtype.val (h ⟨v, hv⟩ ⟨w, hw⟩ hc)),
      fun h j k hc => Subtype.ext (by_contra fun hjk => h j.prop k.prop hjk hc)⟩
  have hreach : ∀ ω, (∃ j : S, G.conn ω (t none) (t (some j))) ↔ ∃ v ∈ S, G.conn ω x v :=
    fun ω => ⟨fun ⟨j, hj⟩ => ⟨j, j.prop, hj⟩, fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, h⟩⟩
  have h := G.reachSepProb_ge hp hG t
  have hy : G.reachProb t p = bernProb p {ω | ∃ v ∈ S, G.conn ω x v} :=
    congrArg (bernProb p) (Set.ext fun ω => hreach ω)
  have hu : G.farSepProb t p = bernProb p {ω | (S : Set V).Pairwise fun v w => ¬G.conn ω v w} :=
    congrArg (bernProb p) (Set.ext fun ω => hsep ω)
  have hD : G.reachSepProb t p = bernProb p {ω | (∃ v ∈ S, G.conn ω x v) ∧
      (S : Set V).Pairwise fun v w => ¬G.conn ω v w} :=
    congrArg (bernProb p) (Set.ext fun ω => and_congr (hreach ω) (hsep ω))
  rw [hy, hu, hD] at h
  have h4 := le_four_mul_reverseHarrisPotential (bernProb_nonneg hp _) (bernProb_le_one hp
    {ω | ∃ v ∈ S, G.conn ω x v})
  nlinarith [bernProb_nonneg hp {ω | (S : Set V).Pairwise fun v w => ¬G.conn ω v w}]

end Network

end Percolation
