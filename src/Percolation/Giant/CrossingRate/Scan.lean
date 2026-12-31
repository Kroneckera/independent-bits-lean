/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ClusterAtoms
public import Percolation.Tools.Probability.ArrivalShift

/-!
# Exploring a cluster with exponential waits

Scan the edges incident to the active vertices first, then read the remaining edges in
any fixed order. Conditioning on the count in the next interval leaves fresh waits, so
completing the scan gives independent Poisson counts even though its order is adaptive.
See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.CrossingRate

/-- Scanned edges, active vertices and counts recorded so far, in that order. -/
abbrev ScanState (V E : Type*) := Finset E × Finset V × (E → ℕ)

variable {V E : Type*}

open Classical in
/-- Choose a fresh edge, giving priority to edges incident to the active set. -/
noncomputable def scanPick (G : Network V E) (S : Finset E) (A : Finset V) : Option E :=
  if h : ∃ f, f ∉ S ∧ ¬Disjoint (G.members f) A then some h.choose
  else if h' : ∃ f, f ∉ S then some h'.choose else none

/-- There is no next edge precisely when all edges have been read. -/
theorem scanPick_none_iff {G : Network V E} {S : Finset E} {A : Finset V} :
    scanPick G S A = none ↔ ∀ f, f ∈ S := by
  unfold scanPick
  split_ifs with h h'
  · obtain ⟨f, hf, -⟩ := h
    exact iff_of_false (by simp) fun hall => hf (hall f)
  · obtain ⟨f, hf⟩ := h'
    exact iff_of_false (by simp) fun hall => hf (hall f)
  · simpa using h'

/-- A selected edge has not yet been read. -/
theorem scanPick_notMem {G : Network V E} {S : Finset E} {A : Finset V} {e : E}
    (h : scanPick G S A = some e) : e ∉ S := by
  unfold scanPick at h
  split_ifs at h with hm hf
  · cases h
    exact hm.choose_spec.1
  · cases h
    exact hf.choose_spec

variable [DecidableEq V] [DecidableEq E]

/-- Record the count and absorb the vertices of a positive edge touching the active set. -/
noncomputable def scanUpd (G : Network V E) (S : Finset E) (A : Finset V) (k : E → ℕ)
    (e : E) (c : ℕ) : ScanState V E :=
  (insert e S, if 0 < c ∧ ¬Disjoint (G.members e) A then A ∪ G.members e else A,
    Function.update k e c)

/-- Read an interval of length `r e` for the next edge and keep the residual sequence. -/
noncomputable def scanStep (G : Network V E) (r : E → ℝ) (τ : ScanState V E) (W : ℕ → ℝ) :
    ScanState V E × (ℕ → ℝ) :=
  match scanPick G τ.1 τ.2.1 with
  | none => (τ, W)
  | some e => (scanUpd G τ.1 τ.2.1 τ.2.2 e (countIn (r e) W), shiftAfter (r e) W)

/-- A completed scan does not consume further waits. -/
theorem scanStep_of_pick_none {G : Network V E} {r : E → ℝ} {S : Finset E} {A : Finset V}
    {k : E → ℕ} (W : ℕ → ℝ) (h : scanPick G S A = none) :
    scanStep G r (S, A, k) W = ((S, A, k), W) := by
  simp only [scanStep, h]

/-- The update and the residual sequence for a specified pick. -/
theorem scanStep_of_pick_some {G : Network V E} {r : E → ℝ} {S : Finset E} {A : Finset V}
    {k : E → ℕ} {e : E} (W : ℕ → ℝ) (h : scanPick G S A = some e) :
    scanStep G r (S, A, k) W =
      (scanUpd G S A k e (countIn (r e) W), shiftAfter (r e) W) := by
  simp only [scanStep, h]

/-- Iterate the scan on the discrete state and the residual sequence together. -/
noncomputable def scanIter (G : Network V E) (r : E → ℝ) (n : ℕ) :
    ScanState V E × (ℕ → ℝ) → ScanState V E × (ℕ → ℝ) :=
  (fun y => scanStep G r y.1 y.2)^[n]

/-- Start the iteration by taking one step. -/
theorem scanIter_succ (G : Network V E) (r : E → ℝ) (n : ℕ) (x : ScanState V E × (ℕ → ℝ)) :
    scanIter G r (n + 1) x = scanIter G r n (scanStep G r x.1 x.2) :=
  Function.iterate_succ_apply _ _ _

/-- End the iteration by taking one step. -/
theorem scanIter_succ' (G : Network V E) (r : E → ℝ) (n : ℕ) (x : ScanState V E × (ℕ → ℝ)) :
    scanIter G r (n + 1) x = scanStep G r (scanIter G r n x).1 (scanIter G r n x).2 :=
  Function.iterate_succ_apply' _ _ _

/-- The counts are measurable in the initial waits. Only the next count, not the full
state space, needs to be countable. -/
theorem measurable_scanIter_counts (G : Network V E) (r : E → ℝ) (n : ℕ) (τ : ScanState V E) :
    Measurable fun W : ℕ → ℝ => (scanIter G r n (τ, W)).1.2.2 := by
  induction n generalizing τ with
  | zero =>
    change Measurable fun _ : ℕ → ℝ => τ.2.2
    exact measurable_const
  | succ n ih =>
    obtain ⟨S, A, k⟩ := τ
    cases hp : scanPick G S A with
    | none =>
      simp only [scanIter_succ, scanStep_of_pick_none _ hp]
      exact ih _
    | some e =>
      simp only [scanIter_succ, scanStep_of_pick_some _ hp]
      have h : Measurable fun p : ℕ × (ℕ → ℝ) =>
          (scanIter G r n (scanUpd G S A k e p.1, p.2)).1.2.2 :=
        measurable_from_prod_countable_right fun c => ih (scanUpd G S A k e c)
      exact h.comp ((measurable_countIn _).prodMk (measurable_shiftAfter _))

variable [Fintype E]

/-- Product Poisson weight of an extension `κ` of the counts `k` recorded on `S`. -/
noncomputable def scanWeight (v : ℝ) (r : E → ℝ) (S : Finset E) (k κ : E → ℕ) : ℝ≥0∞ :=
  open Classical in
  if ∀ f ∈ S, κ f = k f then ∏ f ∈ univ \ S,
    ENNReal.ofReal (Real.exp (-(v * r f)) * (v * r f) ^ κ f / (κ f).factorial) else 0

/-- A completion of nonzero weight agrees with the recorded counts. -/
theorem eqOn_of_scanWeight_ne_zero {v : ℝ} {r : E → ℝ} {S : Finset E} {k κ : E → ℕ}
    (h : scanWeight v r S k κ ≠ 0) : ∀ f ∈ S, κ f = k f := by
  unfold scanWeight at h
  exact of_not_not fun hn => h (ite_eq_right hn)

/-- Once every edge has been read there is just one completion. -/
theorem tsum_scanWeight_univ {v : ℝ} {r : E → ℝ} (k : E → ℕ) (Ψ : (E → ℕ) → ℝ≥0∞) :
    ∑' κ, scanWeight v r univ k κ * Ψ κ = Ψ k := by
  rw [tsum_eq_single k]
  · simp [scanWeight]
  · intro κ hκ
    have hz : scanWeight v r univ k κ = 0 := by
      by_contra hn
      exact hκ (funext fun e => eqOn_of_scanWeight_ne_zero hn e (mem_univ e))
    rw [hz, zero_mul]

private theorem scanWeight_insert {v : ℝ} {r : E → ℝ} {S : Finset E} {e : E} (he : e ∉ S)
    (k κ : E → ℕ) :
    ENNReal.ofReal (Real.exp (-(v * r e)) * (v * r e) ^ κ e / (κ e).factorial) *
        scanWeight v r (insert e S) (Function.update k e (κ e)) κ = scanWeight v r S k κ := by
  have h : (∀ f ∈ insert e S, κ f = Function.update k e (κ e) f) ↔ ∀ f ∈ S, κ f = k f := by
    rw [forall_mem_insert, Function.update_self, eq_self, true_and]
    refine forall_congr' fun f => forall_congr' fun hf => ?_
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hf he)]
  unfold scanWeight
  rw [sdiff_insert, ← mul_prod_erase (univ \ S) _ (mem_sdiff.mpr ⟨mem_univ e, he⟩),
    if_congr h rfl rfl, mul_ite, mul_zero]

/-- Split off the Poisson count of one fresh edge from the law of the completions. -/
theorem tsum_scanWeight_insert {v : ℝ} {r : E → ℝ} {S : Finset E} {e : E} (he : e ∉ S)
    (k : E → ℕ) (Ψ : (E → ℕ) → ℝ≥0∞) :
    ∑' c : ℕ, ENNReal.ofReal (Real.exp (-(v * r e)) * (v * r e) ^ c / c.factorial) *
        ∑' κ, scanWeight v r (insert e S) (Function.update k e c) κ * Ψ κ =
      ∑' κ, scanWeight v r S k κ * Ψ κ := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun κ => ?_
  rw [tsum_eq_single (κ e)]
  · rw [← mul_assoc, scanWeight_insert he]
  · intro c hc
    have hz : scanWeight v r (insert e S) (Function.update k e c) κ = 0 := by
      by_contra hn
      have h := eqOn_of_scanWeight_ne_zero hn e (mem_insert_self e S)
      rw [Function.update_self] at h
      exact hc h.symm
    rw [hz, zero_mul, mul_zero]

/-- After as many steps as there are unread edges, the counts have the conditional product
law given by `scanWeight`. No assumption on the initial active set is needed. -/
theorem lintegral_scanIter {v : ℝ} (hv : 0 < v) (G : Network V E) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (Ψ : (E → ℕ) → ℝ≥0∞) (n : ℕ) :
    ∀ τ : ScanState V E, (univ \ τ.1).card = n →
      ∫⁻ W, Ψ (scanIter G r n (τ, W)).1.2.2 ∂expSeqLaw v =
        ∑' κ, scanWeight v r τ.1 τ.2.2 κ * Ψ κ := by
  induction n with
  | zero =>
    rintro ⟨S, A, k⟩ hcard
    have hS : S = univ := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hcard
      exact eq_univ_of_forall fun f => hcard (mem_univ f)
    subst S
    have := isProbabilityMeasure_expSeqLaw hv
    change ∫⁻ _, Ψ k ∂expSeqLaw v = ∑' κ, scanWeight v r univ k κ * Ψ κ
    rw [lintegral_const, measure_univ, mul_one, tsum_scanWeight_univ]
  | succ n ih =>
    rintro ⟨S, A, k⟩ hcard
    change (univ \ S).card = n + 1 at hcard
    cases hp : scanPick G S A with
    | none =>
      simp [eq_univ_of_forall (scanPick_none_iff.mp hp)] at hcard
    | some e =>
      have he := scanPick_notMem hp
      have hrem : (univ \ insert e S).card = n := by
        rw [sdiff_insert, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ e, he⟩), hcard,
          Nat.add_sub_cancel]
      let F := fun c W => Ψ (scanIter G r n (scanUpd G S A k e c, W)).1.2.2
      have hF : ∀ c, Measurable (F c) := fun c =>
        (measurable_of_countable Ψ).comp (measurable_scanIter_counts G r n _)
      simp only [scanIter_succ, scanStep_of_pick_some _ hp]
      refine (lintegral_countIn_shiftAfter hv (hr e) hF).trans ?_
      refine Eq.trans ?_ (tsum_scanWeight_insert (v := v) (r := r) he k Ψ)
      exact tsum_congr fun c => congrArg (_ * ·) (ih (scanUpd G S A k e c) hrem)

/-- Before any edge has been read, the completion law is the full Poisson law. -/
theorem scanWeight_empty {v : ℝ} (r : E → ℝ) (hr : ∀ e, 0 ≤ v * r e) (κ : E → ℕ) :
    scanWeight v r ∅ 0 κ = ENNReal.ofReal (poissonWeight v r κ) := by
  simp only [scanWeight, notMem_empty, false_implies, implies_true, ↓reduceIte, sdiff_empty,
    poissonWeight]
  rw [ENNReal.ofReal_prod_of_nonneg]
  exact fun f _ => div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (hr f) _))
    (Nat.cast_nonneg _)

/-- Final count vector when the initial active vertices are the members of `e₀`. -/
noncomputable def scanKOut (G : Network V E) (r : E → ℝ) (e₀ : E) (W : ℕ → ℝ) : E → ℕ :=
  (scanIter G r (Fintype.card E) ((∅, G.members e₀, 0), W)).1.2.2

/-- The output of a seeded exploration is measurable in the driving waits. -/
theorem measurable_scanKOut (G : Network V E) (r : E → ℝ) (e₀ : E) :
    Measurable (scanKOut G r e₀) :=
  measurable_scanIter_counts G r _ (∅, G.members e₀, 0)

/-- Testing the seeded output against any nonnegative function gives its Poisson expectation. -/
theorem lintegral_scanKOut {v : ℝ} (hv : 0 < v) (G : Network V E) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (e₀ : E) (Ψ : (E → ℕ) → ℝ≥0∞) :
    ∫⁻ W, Ψ (scanKOut G r e₀ W) ∂expSeqLaw v =
      ∑' κ, ENNReal.ofReal (poissonWeight v r κ) * Ψ κ := by
  refine (lintegral_scanIter hv G hr Ψ (Fintype.card E) (∅, G.members e₀, 0) (by simp)).trans ?_
  exact tsum_congr fun κ => congrArg (· * Ψ κ)
    (scanWeight_empty r (fun f => mul_nonneg hv.le (hr f)) κ)

end Percolation.CrossingRate
