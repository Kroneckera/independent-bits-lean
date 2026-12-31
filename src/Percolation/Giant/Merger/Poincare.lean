/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Set.Card
public import Percolation.Giant.Merger
public import Percolation.Giant.Merger.DeterministicEdges
public import Percolation.Giant.Merger.GapInduction

/-!
# The merger Poincaré inequality

Outline: `GUIDE.md` §8. For bonds, the variance of a function of the cluster partition
is controlled by the squared increments for mergers across positive-bias edges. Applying
the all-pairs version to the mass of a rooted cluster allows arbitrary signed weights.
A single hyperedge on three vertices shows why the restriction to bonds is necessary.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

section Bonds

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E] {G : Network V E} {p : E → ℝ}

/-- **Merger Poincaré inequality** for arbitrary bond biases. Count each pair of distinct
clusters once if some positive-bias edge joins them. -/
theorem Network.IsBond.bernCov_le_mergerEnergy (hG : G.IsBond) (hp : IsBias p)
    (F : Setoid V → ℝ) :
    bernCov p (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ≤ 10 ^ 6 * bernExp p fun ω =>
      open Classical in
      ∑ P ∈ (G.conn ω).classPairs with ∃ e, 0 < p e ∧ G.Crosses (G.conn ω) e P,
        (F ((G.conn ω).mergePair P) - F (G.conn ω)) ^ 2 :=
  G.bernCov_le_mergerEnergy_of_rateBias hp F fun _ hr => hG.bernCov_le_mergerEnergy_rateBias hr F

/-- The merger inequality with all pairs of distinct clusters, adjacent or not. -/
theorem Network.IsBond.bernCov_le_allPairsMergerEnergy (hG : G.IsBond) (hp : IsBias p)
    (F : Setoid V → ℝ) :
    bernCov p (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ≤ 10 ^ 6 * bernExp p fun ω =>
      ∑ P ∈ (G.conn ω).classPairs, (F ((G.conn ω).mergePair P) - F (G.conn ω)) ^ 2 := by
  classical
  exact (hG.bernCov_le_mergerEnergy hp F).trans <| mul_le_mul_of_nonneg_left
    (bernExp_mono hp fun _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => sq_nonneg _) (by positivity)

end Bonds

/-! ### The mass of a rooted cluster -/

section Rooted

variable {V : Type*} [Fintype V]

/-- Attaching the root class to another class increases the rooted mass by exactly that
class's mass. Every pair outside the image of this attachment leaves the mass unchanged. -/
private theorem sum_classPairs_mass_singleton_sub_sq (π : Setoid V) (w : V → ℝ) (a : V) :
    open Classical in
    ∑ P ∈ π.classPairs, ((π.mergePair P).mass w {a} - π.mass w {a}) ^ 2 =
      ∑ B : Quotient π with B ≠ ⟦a⟧, π.classMass w B ^ 2 := by
  classical
  symm
  refine sum_of_injOn (fun B => s(⟦a⟧, B)) (fun _ _ _ _ => Sym2.congr_right.mp) ?_ ?_ ?_
  · exact fun _ hB => Setoid.mk_mem_classPairs.2 (Ne.symm (mem_filter.1 hB).2)
  · intro P hP hout
    have ha : (⟦a⟧ : Quotient π) ∉ P := by
      rintro h
      obtain ⟨B, rfl⟩ := Sym2.mem_iff_exists.1 h
      exact hout ⟨B, mem_filter.2 ⟨mem_univ _, (Setoid.mk_mem_classPairs.1 hP).symm⟩, rfl⟩
    have hmass : (π.mergePair P).mass w {a} = π.mass w {a} := by
      rw [Setoid.mass_singleton, Setoid.mass_singleton]
      exact sum_congr (filter_congr fun v _ => by simp only [Setoid.mergePair_apply, ha,
        false_and, or_false]) fun _ _ => rfl
    rw [hmass, sub_self, zero_pow two_ne_zero]
  · intro B hB
    obtain ⟨b, rfl⟩ := Quotient.exists_rep B
    have hab : ¬π a b := mt Quotient.sound (Ne.symm (mem_filter.1 hB).2)
    have hnew : ∀ x ∈ ({a} : Finset V), ¬π x b := by
      simpa only [mem_singleton, forall_eq] using hab
    rw [Setoid.mergePair_mk, Setoid.mass_sup_block_of_rel (mem_singleton_self a) (π.refl' a),
      Setoid.mass_insert hnew, add_sub_cancel_left, Setoid.classMass_mk, Setoid.mass_singleton]

/-- For arbitrary signed weights, the variance of the mass of the cluster of `a` is at most
`10 ^ 6` times the expected sum of squared masses of the other clusters. -/
theorem Network.IsBond.bernCov_mass_singleton_le {E : Type*} [Fintype E] [DecidableEq E]
    {G : Network V E} (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p) (w : V → ℝ) (a : V) :
    open Classical in
    bernCov p (fun ω => (G.conn ω).mass w {a}) (fun ω => (G.conn ω).mass w {a}) ≤
      10 ^ 6 * bernExp p fun ω =>
        ∑ B : Quotient (G.conn ω) with B ≠ ⟦a⟧, (G.conn ω).classMass w B ^ 2 := by
  refine (hG.bernCov_le_allPairsMergerEnergy hp (fun π => π.mass w {a})).trans_eq ?_
  exact congrArg (10 ^ 6 * ·) (bernExp_congr p fun ω =>
    sum_classPairs_mass_singleton_sub_sq (G.conn ω) w a)

end Rooted

/-! ### A single three-vertex hyperedge -/

private theorem mergePair_bot_ne_top (P : Sym2 (Quotient (⊥ : Setoid (Fin 3)))) :
    (⊥ : Setoid (Fin 3)).mergePair P ≠ ⊤ := by
  induction P using Sym2.ind with
  | _ A B =>
    obtain ⟨x, rfl⟩ := Quotient.exists_rep A
    obtain ⟨y, rfl⟩ := Quotient.exists_rep B
    rw [Setoid.mergePair_mk, bot_sup_eq, ← Setoid.block_univ, Ne,
      Setoid.block_eq_block_iff Set.nontrivial_univ]
    intro h
    have hcard := Set.ncard_insert_le x {y}
    rw [h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Set.ncard_singleton] at hcard
    exact absurd hcard (by decide)

/-- For one fair three-vertex hyperedge the indicator of connectivity has positive variance,
but every merger of two clusters leaves its value unchanged. -/
theorem exists_hyperedge_mergerPoincare_fails :
    ∃ (G : Network (Fin 3) Unit) (F : Setoid (Fin 3) → ℝ), G.members () = univ ∧
      0 < bernCov (fun _ => 1 / 2) (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ∧
        ∀ ω, ∀ P ∈ (G.conn ω).classPairs, F ((G.conn ω).mergePair P) = F (G.conn ω) := by
  classical
  let G : Network (Fin 3) Unit := ⟨fun _ => univ⟩
  let F (π : Setoid (Fin 3)) : ℝ := if π = ⊤ then 1 else 0
  have hconn (ω : Unit → Bool) : G.conn ω = if ω () then ⊤ else ⊥ := by
    split
    · exact Network.conn_eq_top ‹ω () = true› rfl
    · have hω : ω = (fun _ => false) := funext fun u => by
        cases u
        exact Bool.eq_false_iff.2 ‹¬ω () = true›
      rw [hω, G.conn_false]
  refine ⟨G, F, rfl, ?_, ?_⟩
  · have hF : (fun ω => F (G.conn ω)) = {ω : Unit → Bool | ω () = true}.indicator 1 := by
      funext ω
      rw [hconn]
      cases h : ω () <;> simp [F, h]
    rw [hF, bernCov_indicator_one, Set.inter_self, bernProb_eq_true]
    norm_num
  · intro ω
    by_cases h : ω () = true
    · rw [hconn, ite_eq_left h]
      intro P _
      rw [top_le_iff.1 ((⊤ : Setoid (Fin 3)).le_mergePair P)]
    · rw [hconn, ite_eq_right h]
      intro P _
      simp [F, mergePair_bot_ne_top]

end Percolation
