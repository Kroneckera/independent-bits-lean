/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.Network

/-!
# Connectivity along the spine

A cut separates components when no open edge crosses it. An isolated anchor pair forces
all spokes closed, so the forbidden mass vanishes. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- Number of broken spine edges in `b : Fin k → Bool`. -/
def numBreaks {k : ℕ} (b : Fin k → Bool) : ℕ :=
  (Finset.univ.filter fun z : Fin k => b z = false).card

/-- Terminal partition of `spokePathNetwork k` for spine bits `b` and spoke bits `s`. -/
def spokePathPart (k : ℕ) (b : Fin k → Bool) (s : Fin 6 → Fin (k + 1) → Bool) :
    Setoid (Fin 8) :=
  (spokePathNetwork k).termPartition (spokePathTerm k) (Sum.elim b fun pw => s pw.1 pw.2)

private theorem spokePath_conn_spine_step {k : ℕ} (b : Fin k → Bool)
    (s : Fin 6 → Fin (k + 1) → Bool) {z : Fin k} (hz : b z = true) :
    (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)
      (.inl z.castSucc) (.inl z.succ) :=
  Relation.EqvGen.rel _ _ ⟨.inl z, hz, by simp [spokePathNetwork], by simp [spokePathNetwork]⟩

/-- An open spoke connects its probe to its spine vertex. -/
theorem spokePath_conn_spoke {k : ℕ} (b : Fin k → Bool)
    (s : Fin 6 → Fin (k + 1) → Bool) {p : Fin 6} {w : Fin (k + 1)} (hw : s p w = true) :
    (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2) (.inr p) (.inl w) :=
  Relation.EqvGen.rel _ _
    ⟨.inr (p, w), hw, by simp [spokePathNetwork], by simp [spokePathNetwork]⟩

/-- Two vertices joined by an unbroken interval are connected. -/
theorem spokePath_conn_of_spine_range {k : ℕ} (b : Fin k → Bool)
    (s : Fin 6 → Fin (k + 1) → Bool) {w₁ w₂ : Fin (k + 1)} (hle : w₁.val ≤ w₂.val)
    (hall : ∀ z : Fin k, w₁.val ≤ z.val → z.val < w₂.val → b z = true) :
    (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2) (.inl w₁) (.inl w₂) := by
  have haux : ∀ d : ℕ, ∀ w₁ w₂ : Fin (k + 1), w₂.val = w₁.val + d →
      (∀ z : Fin k, w₁.val ≤ z.val → z.val < w₂.val → b z = true) →
      (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2) (.inl w₁) (.inl w₂) := by
    intro d
    induction d with
    | zero =>
      intro w₁ w₂ heq _
      have : w₁ = w₂ := Fin.ext (by omega)
      subst this
      exact ((spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)).refl _
    | succ d ih =>
      intro w₁ w₂ heq hall'
      let z : Fin k := ⟨w₁.val, by omega⟩
      have hz : b z = true := hall' z le_rfl (by dsimp only [z]; omega)
      have hstep : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)
          (.inl w₁) (.inl z.succ) := by
        have h1 : z.castSucc = w₁ := Fin.ext rfl
        rw [← h1]; exact spokePath_conn_spine_step b s hz
      have hrest := ih z.succ w₂ (by simp [z]; omega) (fun z' h1 h2 =>
        hall' z' (by simp [z] at h1; omega) h2)
      exact ((spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)).trans hstep hrest
  exact haux (w₂.val - w₁.val) w₁ w₂ (by omega) hall

/-- A probe connected to a different vertex has an open spoke. -/
theorem spokePath_exists_spoke_of_conn_probe {k : ℕ} (b : Fin k → Bool)
    (s : Fin 6 → Fin (k + 1) → Bool) {p : Fin 6} {x : Fin (k + 1) ⊕ Fin 6}
    (hconn : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2) (.inr p) x)
    (hne : x ≠ .inr p) : ∃ w : Fin (k + 1), s p w = true := by
  by_contra hnone
  push Not at hnone
  have hinv : ∀ {u v : Fin (k + 1) ⊕ Fin 6},
      (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2) u v →
      (u = .inr p ↔ v = .inr p) := by
    intro u v huv
    induction huv with
    | rel u v hstep =>
      rcases hstep with ⟨e, he, hu, hv⟩
      rcases e with z | ⟨p', w⟩
      · simp only [spokePathNetwork, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp
      · simp only [spokePathNetwork, Finset.mem_insert, Finset.mem_singleton] at hu hv
        by_cases hpp : p' = p
        · subst hpp; exact absurd he (hnone w)
        · rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [hpp]
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hne ((hinv hconn).1 rfl)

/-- Fundamental cut-separation lemma for `spokePathNetwork k`: if no open spine edge crosses `S`
and no probe has open spokes to both `S` and `Sᶜ`, then no vertex in `S` (or probe hitting `S`)
connects to any vertex outside `S` (or probe not hitting `S`). -/
theorem spokePath_cut_invariant {k : ℕ} (b : Fin k → Bool)
    (s : Fin 6 → Fin (k + 1) → Bool) (S : Set (Fin (k + 1)))
    (hspine : ∀ z : Fin k, b z = true → (z.castSucc ∈ S ↔ z.succ ∈ S))
    (hprobe : ∀ p : Fin 6, ∀ w₁ w₂ : Fin (k + 1),
      s p w₁ = true → s p w₂ = true → (w₁ ∈ S ↔ w₂ ∈ S))
    {x y : Fin (k + 1) ⊕ Fin 6} :
    (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2) x y →
    ((match x with | .inl w => w ∈ S | .inr p => ∃ w ∈ S, s p w = true) ↔
     (match y with | .inl w => w ∈ S | .inr p => ∃ w ∈ S, s p w = true)) := by
  intro hconn
  let col : Fin (k + 1) ⊕ Fin 6 → Prop
    | .inl w => w ∈ S
    | .inr p => ∃ w ∈ S, s p w = true
  have hmain : ∀ {u v : Fin (k + 1) ⊕ Fin 6},
      (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2) u v → (col u ↔ col v) := by
    intro u v huv
    induction huv with
    | rel u v hstep =>
      rcases hstep with ⟨e, he, hu, hv⟩
      rcases e with z | ⟨p, w⟩
      · simp only [spokePathNetwork, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact Iff.rfl
        · exact hspine z he
        · exact (hspine z he).symm
        · exact Iff.rfl
      · simp only [spokePathNetwork, Finset.mem_insert, Finset.mem_singleton] at hu hv
        have hpw : col (.inr p) ↔ col (.inl w) :=
          ⟨fun ⟨w', hw'S, hw'⟩ => (hprobe p w' w hw' he).1 hw'S, fun hwS => ⟨w, hwS, he⟩⟩
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact Iff.rfl
        · exact hpw
        · exact hpw.symm
        · exact Iff.rfl
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hmain hconn

/-- The left anchor lies at vertex zero. -/
theorem spokePathTerm_anchorA (k : ℕ) : spokePathTerm k anchorA = .inl 0 := rfl

/-- The right anchor lies at the last vertex. -/
theorem spokePathTerm_anchorB (k : ℕ) : spokePathTerm k anchorB = .inl (Fin.last k) := rfl

/-- The terminal embedding preserves probe labels. -/
theorem spokePathTerm_probeIdx (k : ℕ) (p : Fin 6) :
    spokePathTerm k (probeIdx p) = .inr p := by
  simp [spokePathTerm, terminalEquiv, probeIdx]

/-- If `{anchorA, anchorB}` is an exact block of `spokePathPart k b s`, then EVERY spine edge is
open and EVERY spoke is closed. -/
theorem spokePath_exact_anchorPair_iff {k : ℕ} (b : Fin k → Bool)
    (s : Fin 6 → Fin (k + 1) → Bool) :
    IsExactBlock (spokePathPart k b s) {anchorA, anchorB} ↔
      (∀ z : Fin k, b z = true) ∧ (∀ p w, s p w = false) := by
  let ω := Sum.elim b fun pw : Fin 6 × Fin (k + 1) => s pw.1 pw.2
  have htermA := spokePathTerm_anchorA k
  have htermB := spokePathTerm_anchorB k
  have htermP := spokePathTerm_probeIdx k
  constructor
  · rintro ⟨hin, hout⟩
    have hconnAB : (spokePathNetwork k).conn ω (.inl 0) (.inl (Fin.last k)) :=
      hin anchorA (by simp) anchorB (by simp)
    have hnoP (p : Fin 6) : ¬(spokePathNetwork k).conn ω (.inl 0) (.inr p) := fun h => by
      have hrel : (spokePathPart k b s) anchorA (probeIdx p) := by
        change (spokePathNetwork k).conn ω (spokePathTerm k anchorA) (spokePathTerm k (probeIdx p))
        rwa [htermA, htermP p]
      have hmem := hout anchorA (by simp) (probeIdx p) hrel
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact probeIdx_ne_anchorA p h1
      · exact probeIdx_ne_anchorB p h2
    have hallB : ∀ z : Fin k, b z = true := by
      intro z
      by_contra hbf
      have hbz : b z = false := Bool.eq_false_iff.2 hbf
      have hinv : ∀ {u v : Fin (k + 1) ⊕ Fin 6}, (spokePathNetwork k).conn ω u v →
          (spokePathNetwork k).conn ω (.inl 0) u →
          ((∃ w : Fin (k + 1), u = .inl w ∧ w.val ≤ z.val) ↔
           (∃ w : Fin (k + 1), v = .inl w ∧ w.val ≤ z.val)) := by
        intro u v huv
        induction huv with
        | rel u v hstep =>
          intro hu0
          have hv0 : (spokePathNetwork k).conn ω (.inl 0) v :=
            ((spokePathNetwork k).conn ω).trans hu0 (Relation.EqvGen.rel _ _ hstep)
          rcases u with w₁ | p
          · rcases v with w₂ | p
            · rcases hstep with ⟨e, he, hu, hv⟩
              rcases e with z' | ⟨p, w₀⟩
              · have hne : z'.val ≠ z.val := fun h => by
                  have : z' = z := Fin.ext h
                  subst this; simp [ω, hbz] at he
                simp only [spokePathNetwork, Finset.mem_insert, Finset.mem_singleton,
                  Sum.inl.injEq] at hu hv
                rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                  simp only [Sum.inl.injEq, exists_eq_left', Fin.val_castSucc, Fin.val_succ] <;>
                  omega
              · simp only [spokePathNetwork, Finset.mem_insert, Finset.mem_singleton,
                  reduceCtorEq, Sum.inl.injEq, false_or] at hu hv
                subst hu; subst hv; exact Iff.rfl
            · exact absurd hv0 (hnoP p)
          · exact absurd hu0 (hnoP p)
        | refl _ => intro _; exact Iff.rfl
        | symm u v huv ih =>
          intro hv0
          have hu0 := ((spokePathNetwork k).conn ω).trans hv0
            (((spokePathNetwork k).conn ω).symm huv)
          exact (ih hu0).symm
        | trans u v w huv hvw ih1 ih2 =>
          intro hu0
          have hv0 := ((spokePathNetwork k).conn ω).trans hu0 huv
          exact (ih1 hu0).trans (ih2 hv0)
      have hlast := (hinv hconnAB (((spokePathNetwork k).conn ω).refl _)).1 ⟨0, rfl, Nat.zero_le _⟩
      rcases hlast with ⟨w, hw_eq, hw_le⟩
      have hwl : w = Fin.last k := Sum.inl.inj hw_eq.symm
      subst hwl; simp only [Fin.val_last] at hw_le; omega
    have hallS : ∀ p w, s p w = false := by
      intro p w
      by_contra hsf
      have hsw : s p w = true := by cases h : s p w <;> simp_all
      have hc0w := spokePath_conn_of_spine_range b s (w₁ := 0) (w₂ := w) (Nat.zero_le w.val)
        (fun z _ _ => hallB z)
      have hcpw := spokePath_conn_spoke b s hsw
      exact hnoP p (((spokePathNetwork k).conn ω).trans hc0w
        (((spokePathNetwork k).conn ω).symm hcpw))
    exact ⟨hallB, hallS⟩
  · rintro ⟨hallB, hallS⟩
    have hconnAB : (spokePathNetwork k).conn ω (.inl 0) (.inl (Fin.last k)) :=
      spokePath_conn_of_spine_range b s (w₁ := 0) (w₂ := Fin.last k) (Nat.zero_le _)
        (fun z _ _ => hallB z)
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (spokePathPart k b s).refl _
      · exact hconnAB
      · exact ((spokePathNetwork k).conn ω).symm hconnAB
      · exact (spokePathPart k b s).refl _
    · intro x hx y hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      by_contra hy
      push Not at hy
      have hyP : ∃ p : Fin 6, y = probeIdx p := by
        refine ⟨⟨y.val - 2, by omega⟩, Fin.ext ?_⟩
        have h0 : y.val ≠ 0 := fun h => hy.1 (Fin.ext h)
        have h1 : y.val ≠ 1 := fun h => hy.2 (Fin.ext h)
        simp only [probeIdx]; omega
      rcases hyP with ⟨p, rfl⟩
      have hconnP : (spokePathNetwork k).conn ω (.inr p) (spokePathTerm k x) := by
        have h' : (spokePathNetwork k).conn ω (spokePathTerm k x) (spokePathTerm k (probeIdx p)) :=
          hxy
        rw [htermP p] at h'
        exact ((spokePathNetwork k).conn ω).symm h'
      have hne : spokePathTerm k x ≠ .inr p := by
        rcases hx with rfl | rfl <;> simp [htermA, htermB]
      obtain ⟨w, hw⟩ := spokePath_exists_spoke_of_conn_probe b s hconnP hne
      simp [hallS p w] at hw

/-- On `spokePathLaw`, the anchor-forbidden event `Z` has probability identically `0`. -/
theorem massZ_spokePathLaw_eq_zero {k : ℕ} (r q : ℝ) (cfg : SpokeParams k) :
    massZ (spokePathLaw r q cfg) = 0 := by
  rw [massZ, spokePathLaw, lawProb_termLaw]
  have hempty : {ω : Fin k ⊕ Fin 6 × Fin (k + 1) → Bool |
      (spokePathNetwork k).termPartition (spokePathTerm k) ω
          ∈ anchorForbiddenEvent anchorA anchorB} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hmem
    let b : Fin k → Bool := fun z => ω (.inl z)
    let s : Fin 6 → Fin (k + 1) → Bool := fun p w => ω (.inr (p, w))
    have hω : ω = Sum.elim b fun pw => s pw.1 pw.2 := by
      funext e; rcases e with z | ⟨p, w⟩ <;> rfl
    rw [hω] at hmem
    rcases hmem with ⟨h01, hall, x, y, hx, hy, hxy, hconn_xy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    have hexact : IsExactBlock (spokePathPart k b s) {anchorA, anchorB} := by
      refine ⟨?_, ?_⟩
      · intro u cfg.hu v cfg.hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at cfg.hu cfg.hv
        rcases cfg.hu with rfl | rfl <;> rcases cfg.hv with rfl | rfl
        · exact (spokePathPart k b s).refl _
        · exact h01
        · exact (spokePathPart k b s).symm h01
        · exact (spokePathPart k b s).refl _
      · intro u cfg.hu v huv
        simp only [Finset.mem_insert, Finset.mem_singleton] at cfg.hu ⊢
        rcases cfg.hu with rfl | rfl
        · exact hall v huv
        · exact hall v ((spokePathPart k b s).trans h01 huv)
    obtain ⟨_, hallS⟩ := (spokePath_exact_anchorPair_iff b s).1 hexact
    have hxP : ∃ p : Fin 6, x = probeIdx p := by
      refine ⟨⟨x.val - 2, by omega⟩, Fin.ext ?_⟩
      have h0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
      have h1 : x.val ≠ 1 := fun h => hx1 (Fin.ext h)
      simp only [probeIdx]; omega
    rcases hxP with ⟨p, rfl⟩
    have hconnP : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)
        (.inr p) (spokePathTerm k y) := by
      have h' : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)
          (spokePathTerm k (probeIdx p)) (spokePathTerm k y) := hconn_xy
      rwa [spokePathTerm_probeIdx] at h'
    have hne : spokePathTerm k y ≠ .inr p := by
      intro heq
      have hyP : ∃ p' : Fin 6, y = probeIdx p' := by
        refine ⟨⟨y.val - 2, by omega⟩, Fin.ext ?_⟩
        have h0 : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
        have h1 : y.val ≠ 1 := fun h => hy1 (Fin.ext h)
        simp only [probeIdx]; omega
      rcases hyP with ⟨p', rfl⟩
      rw [spokePathTerm_probeIdx] at heq
      exact hxy (congrArg probeIdx (Sum.inr.inj heq).symm)
    obtain ⟨w, hw⟩ := spokePath_exists_spoke_of_conn_probe b s hconnP hne
    simp [hallS p w] at hw
  rw [hempty, bernProb_empty]

end Percolation.BondChain.Spokes
