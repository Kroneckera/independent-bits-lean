/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.SpineSplit

/-!
# Geometry with at most two breaks

A single break splits the spine into two anchored pieces. An exact free pair requires
at least two breaks and an incidence at each of its probes. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

/-- Every terminal is an anchor, weak probe or screen. -/
theorem fin8_cases_term (x : Fin 8) :
    x = anchorA ∨ x = anchorB ∨ (∃ i : Fin 4, x = weakIdx i) ∨ (∃ sc : Fin 2, x = screenIdx sc) :=
      by
  obtain ⟨b | p, rfl⟩ := terminalEquiv.surjective x
  · cases b
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · right; right
    rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨sc, rfl⟩

/-- Before the only break all vertices connect to the left anchor. -/
theorem spokePath_spineOneBreak_conn_left {k : ℕ} (z : Fin k)
    (s : Fin 6 → Fin (k + 1) → Bool) {w : Fin (k + 1)} (hw : w.val ≤ z.val) :
    (spokePathNetwork k).conn (Sum.elim (spineOneBreak z) fun pw =>
        s pw.1 pw.2) (.inl 0) (.inl w) :=
  spokePath_conn_of_spine_range (spineOneBreak z) s (Nat.zero_le w.val) fun z' _ hz' => by
    simp only [spineOneBreak, decide_eq_true_eq]
    intro h; subst h; omega

/-- After the only break all vertices connect to the right anchor. -/
theorem spokePath_spineOneBreak_conn_right {k : ℕ} (z : Fin k)
    (s : Fin 6 → Fin (k + 1) → Bool) {w : Fin (k + 1)} (hw : z.val < w.val) :
    (spokePathNetwork k).conn (Sum.elim (spineOneBreak z) fun pw => s pw.1 pw.2)
      (.inl w) (.inl (Fin.last k)) :=
  spokePath_conn_of_spine_range (spineOneBreak z) s (Nat.le_of_lt_succ w.isLt) fun z' hz' _ => by
    simp only [spineOneBreak, decide_eq_true_eq]
    intro h; subst h; omega

/-- The initial interval before two breaks is connected to the left anchor. -/
theorem spokePath_spineTwoBreaks_conn_left {k : ℕ} {z₁ z₂ : Fin k} (hlt : z₁ < z₂)
    (s : Fin 6 → Fin (k + 1) → Bool) {w : Fin (k + 1)} (hw : w.val ≤ z₁.val) :
    (spokePathNetwork k).conn (Sum.elim (spineTwoBreaks z₁ z₂) fun pw => s pw.1 pw.2)
      (.inl 0) (.inl w) := by
  have h12 : z₁.val < z₂.val := hlt
  exact spokePath_conn_of_spine_range (spineTwoBreaks z₁ z₂) s (Nat.zero_le w.val) fun z' _ hz' =>
    by
    simp only [spineTwoBreaks, decide_eq_true_eq]
    exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩

/-- The vertices between two consecutive breaks are connected. -/
theorem spokePath_spineTwoBreaks_conn_mid {k : ℕ} {z₁ z₂ : Fin k}
    (s : Fin 6 → Fin (k + 1) → Bool) {w₁ w₂ : Fin (k + 1)}
    (hw₁ : z₁.val < w₁.val ∧ w₁.val ≤ z₂.val) (hw₂ : z₁.val < w₂.val ∧ w₂.val ≤ z₂.val) :
    (spokePathNetwork k).conn (Sum.elim (spineTwoBreaks z₁ z₂) fun pw => s pw.1 pw.2)
      (.inl w₁) (.inl w₂) := by
  rcases le_total w₁.val w₂.val with hle | hle
  · exact spokePath_conn_of_spine_range (spineTwoBreaks z₁ z₂) s hle fun z' h1 h2 => by
      simp only [spineTwoBreaks, decide_eq_true_eq]
      exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩
  · exact Relation.EqvGen.symm _ _ (spokePath_conn_of_spine_range (spineTwoBreaks z₁ z₂) s hle
      fun z' h1 h2 => by
        simp only [spineTwoBreaks, decide_eq_true_eq]
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)

/-- The final interval after two breaks is connected to the right anchor. -/
theorem spokePath_spineTwoBreaks_conn_right {k : ℕ} {z₁ z₂ : Fin k} (hlt : z₁ < z₂)
    (s : Fin 6 → Fin (k + 1) → Bool) {w : Fin (k + 1)} (hw : z₂.val < w.val) :
    (spokePathNetwork k).conn (Sum.elim (spineTwoBreaks z₁ z₂) fun pw => s pw.1 pw.2)
      (.inl w) (.inl (Fin.last k)) :=
  spokePath_conn_of_spine_range (spineTwoBreaks z₁ z₂) s (Nat.le_of_lt_succ w.isLt)
    fun z' hz' _ => by
      simp only [spineTwoBreaks, decide_eq_true_eq]
      have : z₁.val < z₂.val := hlt
      exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩

/-- With every incident spoke closed, the probe is a singleton. -/
theorem spokePath_probe_singleton_of_all_false {k : ℕ} (b : Fin k → Bool)
    (s : Fin 6 → Fin (k + 1) → Bool) (p : Fin 6) (hf : ∀ w, s p w = false) :
    IsSingleton (spokePathPart k b s) (probeIdx p) := by
  intro y hy
  by_contra hne
  have hconn : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)
      (.inr p) (spokePathTerm k y) := by
    have h' : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)
        (spokePathTerm k (probeIdx p)) (spokePathTerm k y) := hy
    rwa [spokePathTerm_probeIdx] at h'
  have hne' : spokePathTerm k y ≠ .inr p := fun heq => hne (by
    rcases fin8_cases_term y with rfl | rfl | ⟨i, rfl⟩ | ⟨sc, rfl⟩
    · simp [spokePathTerm_anchorA] at heq
    · simp [spokePathTerm_anchorB] at heq
    · change spokePathTerm k (probeIdx (weakProbe i)) = _ at heq
      rw [spokePathTerm_probeIdx] at heq
      exact congrArg probeIdx (Sum.inr.inj heq)
    · change spokePathTerm k (probeIdx (screenProbe sc)) = _ at heq
      rw [spokePathTerm_probeIdx] at heq
      exact congrArg probeIdx (Sum.inr.inj heq))
  obtain ⟨w, hw⟩ := spokePath_exists_spoke_of_conn_probe b s hconn hne'
  simp [hf w] at hw

/-- The isolated anchor-pair partition requires an intact spine and no open spokes. -/
theorem spokePath_anchorPair_iff {k : ℕ} (b : Fin k → Bool)
    (s : Fin 6 → Fin (k + 1) → Bool) :
    spokePathPart k b s = anchorPairPart ↔
      b = spineAllOpen k ∧ ∀ p w, s p w = false := by
  constructor
  · intro heq
    have hexact : IsExactBlock (spokePathPart k b s) {anchorA, anchorB} := by
      rw [heq]
      refine ⟨fun x hx y hy => ?_, fun x hx y hxy => ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        exact Or.inr ⟨by simpa using hx, by simpa using hy⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hxy with rfl | ⟨_, hy⟩
        · exact hx
        · simpa using hy
    obtain ⟨hb, hs⟩ := (spokePath_exact_anchorPair_iff b s).1 hexact
    exact ⟨funext hb, hs⟩
  · rintro ⟨rfl, hs⟩
    have hexact := (spokePath_exact_anchorPair_iff (spineAllOpen k) s).2 ⟨fun _ => rfl, hs⟩
    ext x y
    change spokePathPart k (spineAllOpen k) s x y ↔
      (x = y ∨ x ∈ ({anchorA, anchorB} : Set (Fin 8)) ∧ y ∈ ({anchorA, anchorB} : Set (Fin 8)))
    constructor
    · intro hxy
      rcases fin8_cases_term x with rfl | rfl | ⟨i, rfl⟩ | ⟨sc, rfl⟩
      · have hy := hexact.2 anchorA (by simp) y hxy
        exact Or.inr ⟨Or.inl rfl, by simpa using hy⟩
      · have hy := hexact.2 anchorB (by simp) y hxy
        exact Or.inr ⟨Or.inr rfl, by simpa using hy⟩
      · exact Or.inl (spokePath_probe_singleton_of_all_false _ s (weakProbe i) (hs _) y hxy).symm
      · exact Or.inl (spokePath_probe_singleton_of_all_false _ s (screenProbe sc) (hs _) y hxy).symm
    · rintro (rfl | ⟨hx, hy⟩)
      · exact (spokePathPart k (spineAllOpen k) s).refl _
      · exact hexact.1 x (by simpa using hx) y (by simpa using hy)

/-- On an intact spine a probe is hit exactly when one of its spokes opens. -/
theorem spokePath_allOpen_probeHit_iff {k : ℕ} (s : Fin 6 → Fin (k + 1) →
    Bool) (p : Fin 6) :
    spokePathPart k (spineAllOpen k) s ∈ probeHitEvent p ↔ ∃ w : Fin (k + 1), s p w = true := by
  constructor
  · intro hhit
    unfold probeHitEvent IsSingleton at hhit
    simp only [Set.mem_ofPred_eq, not_forall] at hhit
    rcases hhit with ⟨y, hrel, hne⟩
    have hconn : (spokePathNetwork k).conn (Sum.elim (spineAllOpen k) fun pw => s pw.1 pw.2)
        (.inr p) (spokePathTerm k y) := by
      have h' : (spokePathNetwork k).conn (Sum.elim (spineAllOpen k) fun pw => s pw.1 pw.2)
          (spokePathTerm k (probeIdx p)) (spokePathTerm k y) := hrel
      rwa [spokePathTerm_probeIdx] at h'
    have hne' : spokePathTerm k y ≠ .inr p := fun heq => hne (by
      rcases fin8_cases_term y with rfl | rfl | ⟨i, rfl⟩ | ⟨sc, rfl⟩
      · simp [spokePathTerm_anchorA] at heq
      · simp [spokePathTerm_anchorB] at heq
      · change spokePathTerm k (probeIdx (weakProbe i)) = _ at heq
        rw [spokePathTerm_probeIdx] at heq
        exact congrArg probeIdx (Sum.inr.inj heq)
      · change spokePathTerm k (probeIdx (screenProbe sc)) = _ at heq
        rw [spokePathTerm_probeIdx] at heq
        exact congrArg probeIdx (Sum.inr.inj heq))
    exact spokePath_exists_spoke_of_conn_probe (spineAllOpen k) s hconn hne'
  · rintro ⟨w, hw⟩ hsing
    have h0w := spokePath_conn_of_spine_range (spineAllOpen k) s (w₁ := 0) (w₂ := w)
      (Nat.zero_le _) (fun _ _ _ => rfl)
    have hpw := spokePath_conn_spoke (spineAllOpen k) s hw
    have hrel : spokePathPart k (spineAllOpen k) s (probeIdx p) anchorA := by
      change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx p)) (spokePathTerm k anchorA)
      rw [spokePathTerm_probeIdx, spokePathTerm_anchorA]
      exact Relation.EqvGen.trans _ _ _ hpw (Relation.EqvGen.symm _ _ h0w)
    exact probeIdx_ne_anchorA p (hsing anchorA hrel).symm

/-- The intact spine connects its left anchor to every junction. -/
theorem spokePath_spineAllOpen_conn_anchorA {k : ℕ} (s : Fin 6 → Fin (k + 1) → Bool)
    (w : Fin (k + 1)) :
    (spokePathNetwork k).conn (Sum.elim (spineAllOpen k) fun pw => s pw.1 pw.2) (.inl 0) (.inl w) :=
  spokePath_conn_of_spine_range (spineAllOpen k) s (Nat.zero_le _) (fun _ _ _ => rfl)

/-- On a singly broken spine the discrete partition is equivalent to all spokes closed. -/
theorem spokePath_bot_iff_of_oneBreak {k : ℕ} (z : Fin k)
    (s : Fin 6 → Fin (k + 1) → Bool) :
    spokePathPart k (spineOneBreak z) s = ⊥ ↔ ∀ p w, s p w = false := by
  constructor
  · intro hbot p w
    by_contra hsf
    have hsw : s p w = true := by cases h : s p w <;> simp_all
    have hpw := spokePath_conn_spoke (spineOneBreak z) s hsw
    rcases le_or_gt w.val z.val with hle | hgt
    · have h0w := spokePath_spineOneBreak_conn_left z s hle
      have hrel : spokePathPart k (spineOneBreak z) s (probeIdx p) anchorA := by
        change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx p)) (spokePathTerm k anchorA)
        rw [spokePathTerm_probeIdx, spokePathTerm_anchorA]
        exact Relation.EqvGen.trans _ _ _ hpw (Relation.EqvGen.symm _ _ h0w)
      rw [hbot] at hrel
      exact probeIdx_ne_anchorA p hrel
    · have hwk := spokePath_spineOneBreak_conn_right z s hgt
      have hrel : spokePathPart k (spineOneBreak z) s (probeIdx p) anchorB := by
        change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx p)) (spokePathTerm k anchorB)
        rw [spokePathTerm_probeIdx, spokePathTerm_anchorB]
        exact Relation.EqvGen.trans _ _ _ hpw hwk
      rw [hbot] at hrel
      exact probeIdx_ne_anchorB p hrel
  · intro hall
    ext x y
    change spokePathPart k (spineOneBreak z) s x y ↔ x = y
    refine ⟨fun hxy => ?_, fun h => h ▸ (spokePathPart k _ s).refl _⟩
    rcases fin8_cases_term x with rfl | rfl | ⟨i, rfl⟩ | ⟨sc, rfl⟩
    · rcases fin8_cases_term y with rfl | rfl | ⟨i, rfl⟩ | ⟨sc, rfl⟩
      · rfl
      · exfalso
        have hcut := spokePath_cut_invariant (spineOneBreak z) s {w : Fin (k + 1) | w.val ≤ z.val}
          (fun z' hz' => by
            have hne : z' ≠ z := by simpa [spineOneBreak] using hz'
            have hval : z'.val ≠ z.val := fun h => hne (Fin.ext h)
            simp only [Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]; omega)
          (fun p w₁ _ hw₁ => by simp [hall p w₁] at hw₁) hxy
        have h0 : (0 : Fin (k + 1)).val ≤ z.val := Nat.zero_le _
        have hk : (Fin.last k).val ≤ z.val := hcut.1 h0
        simp only [Fin.val_last] at hk; omega
      · exact spokePath_probe_singleton_of_all_false _ s (weakProbe i) (hall _) anchorA
          ((spokePathPart k _ s).symm hxy)
      · exact spokePath_probe_singleton_of_all_false _ s (screenProbe sc) (hall _) anchorA
          ((spokePathPart k _ s).symm hxy)
    · rcases fin8_cases_term y with rfl | rfl | ⟨i, rfl⟩ | ⟨sc, rfl⟩
      · exfalso
        have hcut := spokePath_cut_invariant (spineOneBreak z) s {w : Fin (k + 1) | w.val ≤ z.val}
          (fun z' hz' => by
            have hne : z' ≠ z := by simpa [spineOneBreak] using hz'
            have hval : z'.val ≠ z.val := fun h => hne (Fin.ext h)
            simp only [Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]; omega)
          (fun p w₁ _ hw₁ => by simp [hall p w₁] at hw₁) ((spokePathPart k _ s).symm hxy)
        have hk : (Fin.last k).val ≤ z.val := hcut.1 (Nat.zero_le _)
        simp only [Fin.val_last] at hk; omega
      · rfl
      · exact spokePath_probe_singleton_of_all_false _ s (weakProbe i) (hall _) anchorB
          ((spokePathPart k _ s).symm hxy)
      · exact spokePath_probe_singleton_of_all_false _ s (screenProbe sc) (hall _) anchorB
          ((spokePathPart k _ s).symm hxy)
    · exact (spokePath_probe_singleton_of_all_false _ s (weakProbe i) (hall _) y hxy).symm
    · exact (spokePath_probe_singleton_of_all_false _ s (screenProbe sc) (hall _) y hxy).symm

/-- The discrete partition is impossible on an intact spine. -/
theorem spokePath_not_bot_of_allOpen {k : ℕ} (s : Fin 6 → Fin (k + 1) → Bool) :
    spokePathPart k (spineAllOpen k) s ≠ ⊥ := by
  intro hbot
  have h0k := spokePath_spineAllOpen_conn_anchorA s (Fin.last k)
  have hrel : spokePathPart k (spineAllOpen k) s anchorA anchorB := h0k
  rw [hbot] at hrel
  exact absurd (show anchorA = anchorB from hrel) (by decide)

/-- A free pair of probes requires at least two breaks. -/
theorem spokePath_exactPair_twoBreaks {k : ℕ} (b : Fin k → Bool)
    (s : Fin 6 → Fin (k + 1) → Bool) {i j : Fin 6} (hij : i ≠ j)
    (hex : spokePathPart k b s ∈ exactPairEvent i j) :
    2 ≤ numBreaks b := by
  by_contra hlt
  have hle1 : numBreaks b ≤ 1 := by omega
  have hrel : spokePathPart k b s (probeIdx i) (probeIdx j) := hex.1 _ (by simp) _ (by simp)
  have hconn : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)
      (.inr i) (.inr j) := by
    have h' : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)
        (spokePathTerm k (probeIdx i)) (spokePathTerm k (probeIdx j)) := hrel
    rwa [spokePathTerm_probeIdx, spokePathTerm_probeIdx] at h'
  obtain ⟨w, hw⟩ :=
    spokePath_exists_spoke_of_conn_probe b s hconn (fun h => hij (Sum.inr.inj h).symm)
  have hpw := spokePath_conn_spoke b s hw
  have hnotA : ¬spokePathPart k b s (probeIdx i) anchorA := fun h => by
    have hmem := hex.2 (probeIdx i) (by simp) anchorA h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact probeIdx_ne_anchorA i h1.symm
    · exact probeIdx_ne_anchorA j h2.symm
  have hnotB : ¬spokePathPart k b s (probeIdx i) anchorB := fun h => by
    have hmem := hex.2 (probeIdx i) (by simp) anchorB h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact probeIdx_ne_anchorB i h1.symm
    · exact probeIdx_ne_anchorB j h2.symm
  have hexL : ∃ z₁ : Fin k, z₁.val < w.val ∧ b z₁ = false := by
    by_contra hno
    push Not at hno
    have h0w := spokePath_conn_of_spine_range b s (w₁ := 0) (w₂ := w) (Nat.zero_le _)
      fun z' _ hz' => by cases h : b z' <;> simp_all
    exact hnotA (Relation.EqvGen.trans _ _ _ hpw (Relation.EqvGen.symm _ _ h0w))
  have hexR : ∃ z₂ : Fin k, w.val ≤ z₂.val ∧ b z₂ = false := by
    by_contra hno
    push Not at hno
    have hwk := spokePath_conn_of_spine_range b s (w₁ := w) (w₂ := Fin.last k)
      (Nat.le_of_lt_succ w.isLt) fun z' hz' _ => by cases h : b z' <;> simp_all
    exact hnotB (Relation.EqvGen.trans _ _ _ hpw hwk)
  rcases hexL with ⟨z₁, hz₁, hb₁⟩
  rcases hexR with ⟨z₂, hz₂, hb₂⟩
  have hne : z₁ ≠ z₂ := fun h => by subst h; omega
  have hsub : ({z₁, z₂} : Finset (Fin k)) ⊆ Finset.univ.filter (fun z : Fin k => b z = false) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [hb₁, hb₂]
  have h2 : 2 ≤ numBreaks b := by
    rw [numBreaks, ← Finset.card_pair hne]
    exact Finset.card_le_card hsub
  omega

/-- A free pair needs spokes away from both endpoints, avoiding all other probes. -/
theorem spokePath_exactPair_spoke_cond {k : ℕ} (b : Fin k → Bool)
    (s : Fin 6 → Fin (k + 1) → Bool) {i j : Fin 6} (hij : i ≠ j)
    (hex : spokePathPart k b s ∈ exactPairEvent i j) :
    (∀ p : Fin 6, p = i ∨ p = j →
      (∃ w : Fin (k + 1), s p w = true) ∧ s p 0 = false ∧ s p (Fin.last k) = false) ∧
    (∀ w : Fin (k + 1), s i w = true → ∀ p : Fin 6, p ≠ i → p ≠ j → s p w = false) := by
  have hnotA (p : Fin 6) (hp : p = i ∨ p = j) : ¬spokePathPart k b s (probeIdx p) anchorA :=
    fun h => by
    have hmem := hex.2 (probeIdx p) (by rcases hp with rfl | rfl <;> simp) anchorA h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact probeIdx_ne_anchorA i h1.symm
    · exact probeIdx_ne_anchorA j h2.symm
  have hnotB (p : Fin 6) (hp : p = i ∨ p = j) : ¬spokePathPart k b s (probeIdx p) anchorB :=
    fun h => by
    have hmem := hex.2 (probeIdx p) (by rcases hp with rfl | rfl <;> simp) anchorB h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact probeIdx_ne_anchorB i h1.symm
    · exact probeIdx_ne_anchorB j h2.symm
  refine ⟨fun p hp => ⟨?_, ?_, ?_⟩, fun w hw p hpi hpj => ?_⟩
  · rcases hp with rfl | rfl
    · have hrel : spokePathPart k b s (probeIdx p) (probeIdx j) := hex.1 _ (by simp) _ (by simp)
      have hconn : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)
          (.inr p) (.inr j) := by
        change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx p))
          (spokePathTerm k (probeIdx j)) at hrel
        rwa [spokePathTerm_probeIdx, spokePathTerm_probeIdx] at hrel
      exact spokePath_exists_spoke_of_conn_probe b s hconn (fun h => hij (Sum.inr.inj h).symm)
    · have hrel : spokePathPart k b s (probeIdx p) (probeIdx i) := hex.1 _ (by simp) _ (by simp)
      have hconn : (spokePathNetwork k).conn (Sum.elim b fun pw => s pw.1 pw.2)
          (.inr p) (.inr i) := by
        change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx p))
          (spokePathTerm k (probeIdx i)) at hrel
        rwa [spokePathTerm_probeIdx, spokePathTerm_probeIdx] at hrel
      exact spokePath_exists_spoke_of_conn_probe b s hconn (fun h => hij (Sum.inr.inj h))
  · by_contra hsf
    have hst : s p 0 = true := by cases h : s p 0 <;> simp_all
    exact hnotA p hp (by
      change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx p)) (spokePathTerm k anchorA)
      rw [spokePathTerm_probeIdx, spokePathTerm_anchorA]
      exact spokePath_conn_spoke b s hst)
  · by_contra hsf
    have hst : s p (Fin.last k) = true := by cases h : s p (Fin.last k) <;> simp_all
    exact hnotB p hp (by
      change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx p)) (spokePathTerm k anchorB)
      rw [spokePathTerm_probeIdx, spokePathTerm_anchorB]
      exact spokePath_conn_spoke b s hst)
  · by_contra hsf
    have hst : s p w = true := by cases h : s p w <;> simp_all
    have hrel : spokePathPart k b s (probeIdx i) (probeIdx p) := by
      change (spokePathNetwork k).conn _ (spokePathTerm k (probeIdx i))
        (spokePathTerm k (probeIdx p))
      rw [spokePathTerm_probeIdx, spokePathTerm_probeIdx]
      exact Relation.EqvGen.trans _ _ _ (spokePath_conn_spoke b s hw)
        (Relation.EqvGen.symm _ _ (spokePath_conn_spoke b s hst))
    have hmem := hex.2 (probeIdx i) (by simp) (probeIdx p) hrel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact hpi (probeIdx_injective h1)
    · exact hpj (probeIdx_injective h2)

/-- Zero breaks characterize the intact configuration. -/
theorem spokePath_numBreaks_eq_zero_iff {k : ℕ} (b : Fin k → Bool) :
    numBreaks b = 0 ↔ b = spineAllOpen k := by
  rw [numBreaks, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext z
    have := h (Finset.mem_univ z)
    cases h' : b z <;> simp_all [spineAllOpen]
  · rintro rfl z _; simp [spineAllOpen]

/-- A single break determines a unique closed edge. -/
theorem spokePath_numBreaks_eq_one_iff {k : ℕ} (b : Fin k → Bool) :
    numBreaks b = 1 ↔ ∃ z : Fin k, b = spineOneBreak z := by
  rw [numBreaks, Finset.card_eq_one]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, funext fun z' => ?_⟩
    have hmem : z' ∈ Finset.univ.filter (fun w : Fin k => b w = false) ↔ z' = z := by
      rw [hz, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases hzz : z' = z
    · subst hzz; simp [spineOneBreak, hmem.2 rfl]
    · have hnf : b z' ≠ false := mt hmem.1 hzz
      cases h' : b z' <;> simp_all [spineOneBreak]
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    ext z'; simp [spineOneBreak]

private theorem spokePath_numBreaks_eq_two_iff {k : ℕ} (b : Fin k → Bool) :
    numBreaks b = 2 ↔ ∃ z₁ z₂ : Fin k, z₁ < z₂ ∧ b = spineTwoBreaks z₁ z₂ := by
  rw [numBreaks, Finset.card_eq_two]
  constructor
  · rintro ⟨a, c, hac, hpair⟩
    have hord : ∃ z₁ z₂ : Fin k, z₁ < z₂ ∧ ({a, c} : Finset (Fin k)) = {z₁, z₂} := by
      rcases lt_or_gt_of_ne hac with hlt | hgt
      · exact ⟨a, c, hlt, rfl⟩
      · exact ⟨c, a, hgt, Finset.pair_comm a c⟩
    rcases hord with ⟨z₁, z₂, hlt, hpeq⟩
    rw [hpeq] at hpair
    refine ⟨z₁, z₂, hlt, funext fun z' => ?_⟩
    have hmem : b z' = false ↔ z' = z₁ ∨ z' = z₂ := by
      have := Finset.ext_iff.1 hpair z'
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] using this
    by_cases h1 : z' = z₁
    · subst h1; simp [spineTwoBreaks, hmem.2 (Or.inl rfl)]
    · by_cases h2 : z' = z₂
      · subst h2; simp [spineTwoBreaks, hmem.2 (Or.inr rfl)]
      · have hnf : b z' ≠ false := fun hf => by rcases hmem.1 hf with h | h <;> contradiction
        cases h' : b z' <;> simp_all [spineTwoBreaks]
  · rintro ⟨z₁, z₂, hlt, rfl⟩
    refine ⟨z₁, z₂, hlt.ne, ?_⟩
    ext z'
    by_cases h1 : z' = z₁ <;> by_cases h2 : z' = z₂ <;> simp [spineTwoBreaks, h1, h2]

/-- Sum the one-break layer by indexing the unique closed edge. -/
theorem sum_spine_numBreaks_eq_one {k : ℕ} (g : (Fin k → Bool) → ℝ) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b = 1), g b =
      ∑ z : Fin k, g (spineOneBreak z) := by
  symm
  refine Finset.sum_bij (fun z _ => spineOneBreak z)
    (fun z _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, numBreaks_spineOneBreak z⟩)
    (fun z₁ _ z₂ _ heq => by
      by_contra hne; have := congrFun heq z₁; simp [spineOneBreak, hne] at this)
    (fun b hb => by
      obtain ⟨z, rfl⟩ := (spokePath_numBreaks_eq_one_iff b).1 (Finset.mem_filter.1 hb).2
      exact ⟨z, Finset.mem_univ z, rfl⟩)
    (fun _ _ => rfl)

/-- Sum the two-break layer by indexing the increasing pair of closed edges. -/
theorem sum_spine_numBreaks_eq_two {k : ℕ} (g : (Fin k → Bool) → ℝ) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b = 2), g b =
      ∑ p ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2),
        g (spineTwoBreaks p.1 p.2) := by
  symm
  refine Finset.sum_bij (fun p _ => spineTwoBreaks p.1 p.2)
    (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      numBreaks_spineTwoBreaks (Finset.mem_filter.1 hp).2⟩)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have h1' : p₁.1.val < p₁.2.val := (Finset.mem_filter.1 hp₁).2
      have h2' : p₂.1.val < p₂.2.val := (Finset.mem_filter.1 hp₂).2
      have hf1 := congrFun heq p₁.1; have hf2 := congrFun heq p₁.2
      simp only [spineTwoBreaks, ne_eq, not_true_eq_false, false_and, and_false,
        decide_false] at hf1 hf2
      have h1a : p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 := by
        by_contra h; push Not at h; simp [h.1, h.2] at hf1
      have h1b : p₁.2 = p₂.1 ∨ p₁.2 = p₂.2 := by
        by_contra h; push Not at h; simp [h.1, h.2] at hf2
      rcases h1a with ha | ha <;> rcases h1b with hb | hb
      · exfalso; have := congrArg Fin.val ha; have := congrArg Fin.val hb; omega
      · exact Prod.ext ha hb
      · exfalso; have := congrArg Fin.val ha; have := congrArg Fin.val hb; omega
      · exfalso; have := congrArg Fin.val ha; have := congrArg Fin.val hb; omega)
    (fun b hb => by
      obtain ⟨z₁, z₂, hlt, rfl⟩ := (spokePath_numBreaks_eq_two_iff b).1 (Finset.mem_filter.1 hb).2
      exact ⟨(z₁, z₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
    (fun _ _ => rfl)

end Percolation.BondChain.Spokes
