/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Pinned
public import Percolation.Law.Classes

/-!
# Removing deterministic edges

See `GUIDE.md` §10. Positive mass on the discrete partition allows a hyperedge law to be
represented with injective terminals and only strictly interior biases.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.SmallDefinable

/-- Contract the sure components and discard impossible edges. Positive mass at the discrete
partition guarantees that the terminal map after contraction is injective. -/
theorem exists_strict_interior_of_pos_bot {T V E : Type} [Finite V]
    [Fintype E] [DecidableEq E] (G : Network V E) (t : T → V) {p : E → ℝ} (hp : IsBias p)
    (hbot : 0 < G.termLaw t p ⊥) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : DecidableEq V')
      (_ : Fintype E') (_ : DecidableEq E')
      (G' : Network V' E') (t' : T → V') (p' : E' → ℝ),
      t'.Injective ∧ (∀ e, 0 < p' e ∧ p' e < 1) ∧
      G'.termLaw t' p' = G.termLaw t p := by
  classical
  have hex : ∃ ω₀ : E → Bool, 0 < bernWeight p ω₀ ∧ G.termPartition t ω₀ = ⊥ := by
    rw [Network.termLaw_apply, bernProb_setOf_eq_sum] at hbot
    by_contra hno
    have hle : ∑ ω with G.termPartition t ω = ⊥, bernWeight p ω ≤ 0 :=
      sum_nonpos fun ω hω => by
        by_contra hpos
        exact hno ⟨ω, lt_of_not_ge hpos, (mem_filter.1 hω).2⟩
    linarith
  obtain ⟨ω₀, hω₀_pos, hω₀_bot⟩ := hex
  let ω₁ : E → Bool := fun e => decide (p e = 1)
  have hle₁ : ω₁ ≤ ω₀ := fun e => by
    dsimp only [ω₁]
    by_cases h1 : p e = 1
    · simp [h1, ((bernWeight_pos_iff hp).1 hω₀_pos e).2 h1]
    · simp [h1]
  have hbot₁ : G.termPartition t ω₁ = ⊥ :=
    le_bot_iff.1 (hω₀_bot ▸ G.monotone_termPartition t hle₁)
  let V' := Quotient (G.conn ω₁)
  let : Finite V' := Quotient.finite (G.conn ω₁)
  let : Fintype V' := Fintype.ofFinite V'
  let : DecidableEq V' := Classical.decEq V'
  let E' := {e : E // 0 < p e ∧ p e < 1}
  let q : V → V' := Quotient.mk (G.conn ω₁)
  let G' : Network V' E' := (G.comp Subtype.val).map q
  let t' : T → V' := q ∘ t
  let p' : E' → ℝ := fun e => p e.val
  have ht' : t'.Injective := fun u v huv => by
    dsimp only [t', q, Function.comp_apply] at huv
    exact (Setoid.ext_iff.1 hbot₁ u v).1 (Quotient.exact (s := G.conn ω₁) huv)
  have hker : Setoid.ker q = G.conn ω₁ := by
    ext x y
    exact Quotient.eq (r := G.conn ω₁)
  have hconn_eq : ∀ ω : E → Bool,
      ((∀ e, p e = 0 → ω e = false) ∧ (∀ e, p e = 1 → ω e = true)) →
      G'.termPartition t' (ω ∘ (Subtype.val : E' → E)) = G.termPartition t ω := by
    intro ω ⟨h0, h1⟩
    have hsup : (G.comp (Subtype.val : E' → E)).conn (ω ∘ Subtype.val) ⊔ G.conn ω₁ =
        G.conn ω := by
      refine le_antisymm (sup_le ?_ ?_) ?_
      · exact Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => .rel _ _ ⟨e.val, he, hx, hy⟩
      · exact G.conn_mono fun e => by
          dsimp only [ω₁]
          by_cases hp1 : p e = 1
          · simp [hp1, h1 e hp1]
          · simp [hp1]
      · refine Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => ?_
        rcases lt_or_eq_of_le (hp e).1 with hpos | hp0
        · rcases lt_or_eq_of_le (hp e).2 with hlt | hp1
          · exact (le_sup_left : (G.comp (Subtype.val : E' → E)).conn _ ≤ _)
              (.rel _ _ ⟨⟨e, hpos, hlt⟩, he, hx, hy⟩)
          · exact (le_sup_right : G.conn ω₁ ≤ _)
              (.rel _ _ ⟨e, by simp [ω₁, hp1], hx, hy⟩)
        · rw [h0 e hp0.symm] at he
          exact absurd he Bool.false_ne_true
    rw [Network.termPartition, Network.termPartition, Network.conn_map,
      Setoid.comap_comp, Setoid.comap_map_eq_sup_ker, hker, hsup]
  refine ⟨V', E', inferInstance, inferInstance, inferInstance, inferInstance,
    G', t', p', ht', fun e => e.property, ?_⟩
  funext π
  rw [Network.termLaw_apply, Network.termLaw_apply]
  have hcomp := bernProb_comp_embedding
    (Function.Embedding.subtype fun e : E => 0 < p e ∧ p e < 1)
    p {ω' | G'.termPartition t' ω' = π}
  change bernProb p {ω | G'.termPartition t' (ω ∘ Subtype.val) = π} =
    bernProb p' {ω' | G'.termPartition t' ω' = π} at hcomp
  rw [← hcomp]
  exact bernProb_congr_of_pinned fun ω h₀ h₁ => by
    simp only [Set.mem_ofPred_eq, hconn_eq ω ⟨h₀, h₁⟩]

end Percolation.SmallDefinable
