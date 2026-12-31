/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.Scan

/-!
# Invariants of cluster exploration

During exploration every edge read so far meets the active vertices. Once no fresh edge
meets them, the padding steps preserve these vertices and all counts already seen.
Throughout the scan the elapsed length is the sum of the scanned rates, and its arrival
count is the sum of the recorded counts. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*}

/-- Unread edges carry zero counts. -/
abbrev ScanZero (τ : ScanState V E) : Prop := ∀ f, f ∉ τ.1 → τ.2.2 f = 0

/-- Every scanned edge meets the active set. -/
abbrev PhaseOne (G : Network V E) (τ : ScanState V E) : Prop :=
  ∀ f ∈ τ.1, ¬Disjoint (G.members f) τ.2.1

/-- No unread edge meets the active set. -/
abbrev PhaseTwo (G : Network V E) (τ : ScanState V E) : Prop :=
  ∀ f, f ∉ τ.1 → Disjoint (G.members f) τ.2.1

/-- Every member of the seed edge is active. -/
abbrev ScanSeed (G : Network V E) (e₀ : E) (τ : ScanState V E) : Prop :=
  G.members e₀ ⊆ τ.2.1

/-- All active vertices are reachable after adding the seed atom. -/
abbrev ScanConn [DecidableEq E] (G : Network V E) (e₀ : E) (x₀ : V) (τ : ScanState V E) : Prop :=
  ∀ u ∈ τ.2.1, G.conn (openOfCount (Function.update τ.2.2 e₀ (τ.2.2 e₀ + 1))) x₀ u

/-- Every scanned positive edge touching the active set lies inside it. -/
abbrev ScanClosed (G : Network V E) (τ : ScanState V E) : Prop :=
  ∀ f ∈ τ.1, 0 < τ.2.2 f → ¬Disjoint (G.members f) τ.2.1 → G.members f ⊆ τ.2.1

/-- The residual waits and the total count come from the same initial interval. -/
abbrev ScanCount (r : E → ℝ) (W₀ : ℕ → ℝ) (τ : ScanState V E) (W : ℕ → ℝ) : Prop :=
  W = shiftAfter (∑ f ∈ τ.1, r f) W₀ ∧ countIn (∑ f ∈ τ.1, r f) W₀ = ∑ f ∈ τ.1, τ.2.2 f

/-- The geometric and counting invariants of a seeded exploration. -/
abbrev ScanInv [DecidableEq E] (G : Network V E) (r : E → ℝ) (e₀ : E) (x₀ : V) (W₀ : ℕ → ℝ)
    (x : ScanState V E × (ℕ → ℝ)) : Prop :=
  ScanZero x.1 ∧ ScanSeed G e₀ x.1 ∧ ScanConn G e₀ x₀ x.1 ∧ (PhaseOne G x.1 ∨ PhaseTwo G x.1) ∧
    ScanClosed G x.1 ∧ ScanCount r W₀ x.1 x.2

variable {G : Network V E} {S : Finset E} {A : Finset V} {K : E → ℕ} {e : E}

/-- Choosing a disjoint edge certifies that only padding remains. -/
theorem phaseTwo_of_pick_disjoint (h : scanPick G S A = some e) (hd : Disjoint (G.members e) A) :
    PhaseTwo G (S, A, K) := by
  intro f hf
  by_contra hm
  have hex : ∃ f, f ∉ S ∧ ¬Disjoint (G.members f) A := ⟨f, hf, hm⟩
  rw [scanPick, dite_eq_left hex] at h
  cases h
  exact hex.choose_spec.2 hd

/-- Before padding, the selected edge must meet the active set. -/
theorem scanPick_meets_of_not_phaseTwo (h : scanPick G S A = some e)
    (hn : ¬PhaseTwo G (S, A, K)) : ¬Disjoint (G.members e) A :=
  fun hd => hn (phaseTwo_of_pick_disjoint h hd)

/-- Increasing edge counts can only open more edges. -/
theorem openOfCount_mono {k k' : E → ℕ} (h : ∀ f, k f ≤ k' f) :
    openOfCount k ≤ openOfCount k' := by
  intro f
  rw [Bool.le_iff_imp, openOfCount_apply, openOfCount_apply]
  exact fun hf => hf.trans_le (h f)

variable [DecidableEq V] [DecidableEq E]

/-- The updated set of scanned edges. -/
@[simp]
theorem scanUpd_fst (S : Finset E) (A : Finset V) (K : E → ℕ) (e : E) (c : ℕ) :
    (scanUpd G S A K e c).1 = insert e S := rfl

/-- The count on the selected edge is the number of arrivals just read. -/
@[simp]
theorem scanUpd_count_self (S : Finset E) (A : Finset V) (K : E → ℕ) (e : E) (c : ℕ) :
    (scanUpd G S A K e c).2.2 e = c := Function.update_self _ _ _

/-- Counts at the other coordinates do not change. -/
theorem scanUpd_count_of_ne (S : Finset E) (A : Finset V) (K : E → ℕ) {e f : E} (c : ℕ)
    (hf : f ≠ e) : (scanUpd G S A K e c).2.2 f = K f := Function.update_of_ne hf _ _

/-- The active set is unchanged unless a positive edge meets it. -/
theorem scanUpd_active_of_not {c : ℕ} (hn : ¬(0 < c ∧ ¬Disjoint (G.members e) A)) :
    (scanUpd G S A K e c).2.1 = A := ite_eq_right hn

/-- Padding leaves the active vertices unchanged. -/
theorem scanUpd_active_of_disjoint (c : ℕ) (hd : Disjoint (G.members e) A) :
    (scanUpd G S A K e c).2.1 = A := scanUpd_active_of_not fun h => h.2 hd

/-- All members of a positive edge meeting the active set become active. -/
theorem scanUpd_active_of_meet {c : ℕ} (hc : 0 < c) (hm : ¬Disjoint (G.members e) A) :
    (scanUpd G S A K e c).2.1 = A ∪ G.members e := ite_eq_left ⟨hc, hm⟩

/-- Active vertices stay active. -/
theorem subset_scanUpd_active (S : Finset E) (A : Finset V) (K : E → ℕ) (e : E) (c : ℕ) :
    A ⊆ (scanUpd G S A K e c).2.1 := by
  by_cases h : 0 < c ∧ ¬Disjoint (G.members e) A
  · rw [scanUpd_active_of_meet h.1 h.2]
    exact subset_union_left
  · rw [scanUpd_active_of_not h]

/-- Reading a fresh edge preserves zero counts outside the scanned set. -/
theorem scanZero_step (c : ℕ) (hZ : ScanZero (S, A, K)) (_he : e ∉ S) :
    ScanZero (scanUpd G S A K e c) := by
  intro f hf
  rw [scanUpd_fst, mem_insert, not_or] at hf
  rw [scanUpd_count_of_ne S A K c hf.1]
  exact hZ f hf.2

/-- Recording a count on a fresh edge can only increase the count vector. -/
theorem le_scanUpd_counts (c : ℕ) (hZ : ScanZero (S, A, K)) (he : e ∉ S) :
    K ≤ (scanUpd G S A K e c).2.2 :=
  le_update_self_iff.mpr ((hZ e he).le.trans (Nat.zero_le c))

/-- A meeting edge extends phase one. -/
theorem phaseOne_step (c : ℕ) (hP : PhaseOne G (S, A, K)) (hm : ¬Disjoint (G.members e) A) :
    PhaseOne G (scanUpd G S A K e c) := by
  intro f hf hd
  have h := hd.mono_right (subset_scanUpd_active S A K e c)
  rcases mem_insert.mp hf with rfl | hf
  · exact hm h
  · exact hP f hf h

/-- A disjoint step preserves phase two. -/
theorem phaseTwo_step (c : ℕ) (hP : PhaseTwo G (S, A, K)) (hd : Disjoint (G.members e) A) :
    PhaseTwo G (scanUpd G S A K e c) := by
  intro f hf
  rw [scanUpd_active_of_disjoint c hd]
  exact hP f fun h => hf (mem_insert_of_mem h)

/-- Closure is preserved: if the active set grows, all previously scanned edges already
met the old active set. -/
theorem scanClosed_step (c : ℕ) (hCl : ScanClosed G (S, A, K))
    (hQ : PhaseOne G (S, A, K) ∨ PhaseTwo G (S, A, K)) (he : e ∉ S) :
    ScanClosed G (scanUpd G S A K e c) := by
  intro f hf hpos hmeet
  rcases mem_insert.mp hf with rfl | hfS
  · rw [scanUpd_count_self] at hpos
    by_cases hd : Disjoint (G.members f) A
    · rw [scanUpd_active_of_disjoint c hd] at hmeet
      exact (hmeet hd).elim
    · rw [scanUpd_active_of_meet hpos hd]
      exact subset_union_right
  · rw [scanUpd_count_of_ne S A K c (ne_of_mem_of_not_mem hfS he)] at hpos
    refine (hCl f hfS hpos ?_).trans (subset_scanUpd_active S A K e c)
    rcases hQ with hP | hP
    · exact hP f hfS
    · rw [scanUpd_active_of_disjoint c (hP e he)] at hmeet
      exact hmeet

/-- A connectivity step valid with or without an extra seed atom: it suffices that the
old active set is reachable in the new configuration and a positive pick is open there. -/
theorem scanUpd_conn {ω : E → Bool} {x : V} (c : ℕ) (hopen : 0 < c → ω e = true)
    (hconn : ∀ u ∈ A, G.conn ω x u) : ∀ u ∈ (scanUpd G S A K e c).2.1, G.conn ω x u := by
  intro u hu
  by_cases h : 0 < c ∧ ¬Disjoint (G.members e) A
  · rw [scanUpd_active_of_meet h.1 h.2] at hu
    rcases mem_union.mp hu with hu | hu
    · exact hconn u hu
    obtain ⟨a, ha, haA⟩ := not_disjoint_iff.mp h.2
    exact (G.conn _).trans' (hconn a haA) (Network.conn_of_mem_members (hopen h.1) ha hu)
  · rw [scanUpd_active_of_not h] at hu
    exact hconn u hu

/-- Active vertices stay connected to the root when the seed is included. -/
theorem scanConn_step {e₀ : E} {x₀ : V} (c : ℕ) (hZ : ScanZero (S, A, K)) (he : e ∉ S)
    (hConn : ScanConn G e₀ x₀ (S, A, K)) : ScanConn G e₀ x₀ (scanUpd G S A K e c) := by
  let k := (scanUpd G S A K e c).2.2
  have hk : K ≤ k := le_scanUpd_counts c hZ he
  have hseed : k ≤ Function.update k e₀ (k e₀ + 1) := le_update_self_iff.mpr (Nat.le_succ _)
  have hmono : Function.update K e₀ (K e₀ + 1) ≤ Function.update k e₀ (k e₀ + 1) :=
    update_le_update_iff.mpr ⟨Nat.succ_le_succ (hk e₀), fun f _ => hk f⟩
  refine scanUpd_conn c (fun hc => (openOfCount_apply _ _).mpr ?_) fun u hu =>
    G.conn_mono (openOfCount_mono hmono) (hConn u hu)
  exact lt_of_lt_of_le (by simpa only [k, scanUpd_count_self] using hc : 0 < k e) (hseed e)

/-- Reading a fresh edge adds exactly its count to the running total. -/
theorem sum_scanUpd_counts (he : e ∉ S) (c : ℕ) :
    ∑ f ∈ (scanUpd G S A K e c).1, (scanUpd G S A K e c).2.2 f = c + ∑ f ∈ S, K f := by
  change ∑ f ∈ insert e S, Function.update K e c f = _
  rw [sum_insert he, Function.update_self, sum_update_of_notMem he]

/-- Concatenating the scanned interval and the new edge interval preserves the count and
residual-sequence identities. -/
theorem scanCount_step (G : Network V E) {r : E → ℝ} {W₀ W : ℕ → ℝ} (hW₀ : GoodSeq W₀)
    (hr : ∀ e, 0 ≤ r e) (he : e ∉ S) (hC : ScanCount r W₀ (S, A, K) W) :
    ScanCount r W₀ (scanUpd G S A K e (countIn (r e) W)) (shiftAfter (r e) W) := by
  have hR := sum_nonneg (s := S) fun f _ => hr f
  obtain ⟨hW, hcnt⟩ := hC
  dsimp only at hW hcnt
  have hsum : ∑ f ∈ insert e S, r f = (∑ f ∈ S, r f) + r e := by
    rw [sum_insert he, add_comm]
  constructor
  · rw [scanUpd_fst, hsum, hW, shiftAfter_add hW₀ hR (hr e)]
  · rw [sum_scanUpd_counts he, scanUpd_fst, hsum, countIn_add_eq hW₀ hR (hr e), hcnt, ← hW,
      add_comm]

omit [DecidableEq V] in
/-- At time zero only the seed vertices are active and the full sequence remains. -/
theorem scanInv_init (G : Network V E) {r : E → ℝ} {W₀ : ℕ → ℝ} (hW₀ : GoodSeq W₀)
    (e₀ : E) {x₀ : V} (hx₀ : x₀ ∈ G.members e₀) :
    ScanInv G r e₀ x₀ W₀ ((∅, G.members e₀, 0), W₀) := by
  refine ⟨fun _ _ => rfl, subset_rfl, ?_, Or.inl ?_, ?_, ?_⟩
  · intro u hu
    exact Network.conn_of_mem_members (by simp) hx₀ hu
  · exact fun f hf => (notMem_empty f hf).elim
  · exact fun f hf => (notMem_empty f hf).elim
  · simp only [ScanCount, sum_empty, shiftAfter_zero_of_goodSeq hW₀, countIn_zero_of_goodSeq hW₀,
      and_self]

/-- One scan step preserves all invariants. -/
theorem scanInv_step (G : Network V E) {r : E → ℝ} {W₀ : ℕ → ℝ} (hW₀ : GoodSeq W₀)
    (hr : ∀ e, 0 ≤ r e) {e₀ : E} {x₀ : V} (y : ScanState V E × (ℕ → ℝ))
    (hy : ScanInv G r e₀ x₀ W₀ y) : ScanInv G r e₀ x₀ W₀ (scanStep G r y.1 y.2) := by
  obtain ⟨⟨S, A, K⟩, W⟩ := y
  cases hp : scanPick G S A with
  | none =>
    rw [scanStep_of_pick_none W hp]
    exact hy
  | some e =>
    obtain ⟨hZ, hSeed, hConn, hQ, hCl, hC⟩ := hy
    have he := scanPick_notMem hp
    rw [scanStep_of_pick_some W hp]
    refine ⟨scanZero_step _ hZ he, hSeed.trans (subset_scanUpd_active S A K e _),
      scanConn_step _ hZ he hConn, ?_, scanClosed_step _ hCl hQ he, scanCount_step G hW₀ hr he hC⟩
    by_cases hd : Disjoint (G.members e) A
    · exact Or.inr (phaseTwo_step _ (phaseTwo_of_pick_disjoint hp hd) hd)
    · exact Or.inl (phaseOne_step _ (hQ.resolve_right fun h => hd (h e he)) hd)

/-- The seeded run satisfies the invariants at each time. -/
theorem scanInv_iter (G : Network V E) {r : E → ℝ} {W₀ : ℕ → ℝ} (hW₀ : GoodSeq W₀)
    (hr : ∀ e, 0 ≤ r e) (e₀ : E) {x₀ : V} (hx₀ : x₀ ∈ G.members e₀) (t : ℕ) :
    ScanInv G r e₀ x₀ W₀ (scanIter G r t ((∅, G.members e₀, 0), W₀)) := by
  induction t with
  | zero => exact scanInv_init G hW₀ e₀ hx₀
  | succ t ih =>
    rw [scanIter_succ']
    exact scanInv_step G hW₀ hr _ ih

/-- Each step reads another edge until all have been read. -/
theorem scanIter_card [Fintype E] (G : Network V E) (r : E → ℝ) (x : ScanState V E × (ℕ → ℝ))
    (t : ℕ) : t ≤ (scanIter G r t x).1.1.card ∨ (scanIter G r t x).1.1 = univ := by
  induction t with
  | zero => exact Or.inl (Nat.zero_le _)
  | succ t ih =>
    rw [scanIter_succ']
    generalize scanIter G r t x = y at ih ⊢
    obtain ⟨⟨S, A, K⟩, W⟩ := y
    cases hp : scanPick G S A with
    | none =>
      rw [scanStep_of_pick_none W hp]
      exact Or.inr (eq_univ_of_forall (scanPick_none_iff.mp hp))
    | some e =>
      have he := scanPick_notMem hp
      rw [scanStep_of_pick_some W hp, scanUpd_fst, card_insert_of_notMem he]
      dsimp only at ih
      exact Or.inl (Nat.succ_le_succ (ih.resolve_right fun hu => he (hu.symm ▸ mem_univ e)))

/-- A step before the onset of padding stays in phase one. -/
theorem phaseOne_scanStep (G : Network V E) (r : E → ℝ) (y : ScanState V E × (ℕ → ℝ))
    (hP : PhaseOne G y.1) (hn : ¬PhaseTwo G y.1) : PhaseOne G (scanStep G r y.1 y.2).1 := by
  obtain ⟨⟨S, A, K⟩, W⟩ := y
  cases hp : scanPick G S A with
  | none => exact (hn fun f hf => (hf (scanPick_none_iff.mp hp f)).elim).elim
  | some e =>
    rw [scanStep_of_pick_some W hp]
    exact phaseOne_step _ hP (scanPick_meets_of_not_phaseTwo hp hn)

/-- A padding step fixes the active vertices and all previously recorded counts. -/
theorem phaseTwo_scanStep (G : Network V E) (r : E → ℝ) (y : ScanState V E × (ℕ → ℝ))
    (hP : PhaseTwo G y.1) :
    PhaseTwo G (scanStep G r y.1 y.2).1 ∧ (scanStep G r y.1 y.2).1.2.1 = y.1.2.1 ∧
      y.1.1 ⊆ (scanStep G r y.1 y.2).1.1 ∧
      ∀ f ∈ y.1.1, (scanStep G r y.1 y.2).1.2.2 f = y.1.2.2 f := by
  obtain ⟨⟨S, A, K⟩, W⟩ := y
  cases hp : scanPick G S A with
  | none =>
    rw [scanStep_of_pick_none W hp]
    exact ⟨hP, rfl, subset_rfl, fun _ _ => rfl⟩
  | some e =>
    have he := scanPick_notMem hp
    have hd := hP e he
    rw [scanStep_of_pick_some W hp]
    exact ⟨phaseTwo_step _ hP hd, scanUpd_active_of_disjoint _ hd, subset_insert _ _,
      fun _ hf => scanUpd_count_of_ne S A K _ (ne_of_mem_of_not_mem hf he)⟩

/-- Once phase two starts the active set and all counts on edges read so far are frozen. -/
theorem phaseTwo_iter (G : Network V E) (r : E → ℝ) (x : ScanState V E × (ℕ → ℝ)) (t₁ : ℕ)
    (h : PhaseTwo G (scanIter G r t₁ x).1) (d : ℕ) :
    PhaseTwo G (scanIter G r (t₁ + d) x).1 ∧
      (scanIter G r (t₁ + d) x).1.2.1 = (scanIter G r t₁ x).1.2.1 ∧
      (scanIter G r t₁ x).1.1 ⊆ (scanIter G r (t₁ + d) x).1.1 ∧
      ∀ f ∈ (scanIter G r t₁ x).1.1,
        (scanIter G r (t₁ + d) x).1.2.2 f = (scanIter G r t₁ x).1.2.2 f := by
  induction d with
  | zero => exact ⟨h, rfl, subset_rfl, fun _ _ => rfl⟩
  | succ d ih =>
    obtain ⟨hP, hA, hS, hK⟩ := ih
    rw [← Nat.add_assoc, scanIter_succ']
    obtain ⟨hP', hA', hS', hK'⟩ := phaseTwo_scanStep G r (scanIter G r (t₁ + d) x) hP
    exact ⟨hP', hA'.trans hA, hS.trans hS', fun f hf => (hK' f (hS hf)).trans (hK f hf)⟩

/-- Phase one holds up to and including the first phase-two state. -/
theorem phaseOne_iter (G : Network V E) {r : E → ℝ} {W₀ : ℕ → ℝ} (e₀ : E) (t₁ : ℕ)
    (hn : ∀ t < t₁, ¬PhaseTwo G (scanIter G r t ((∅, G.members e₀, 0), W₀)).1) :
    ∀ t ≤ t₁, PhaseOne G (scanIter G r t ((∅, G.members e₀, 0), W₀)).1 := by
  intro t ht
  induction t with
  | zero => exact fun f hf => (notMem_empty f hf).elim
  | succ t ih =>
    rw [scanIter_succ']
    exact phaseOne_scanStep G r _ (ih (Nat.le_of_succ_le ht)) (hn t ht)

end Percolation.CrossingRate
