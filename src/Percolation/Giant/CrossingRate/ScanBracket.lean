/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Percolation.Giant.CrossingRate.ScanInvariants

/-!
# The stopping bracket and prefix dependence of a seeded scan

If the seeded size is less than `m`, every interval read before padding ends before the
`(m - 1)`-st arrival. Replaying just those waits reproduces the discrete state at the
transition to padding, hence both the incident rate and the size. Applying this observation
in both directions decides the threshold event. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

/-! ### Stopping the seeded scan and integrating cluster counts -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.CrossingRate

variable {V E : Type*}

/-- A connected active set containing the root and closed under open edges is its cluster. -/
theorem clusterSet_seed_eq [Fintype V] (G : Network V E) {x₀ : V} {κK : E → ℕ} (A : Finset V)
    (hx : x₀ ∈ A)
    (hCl : ∀ f, 0 < κK f → ¬Disjoint (G.members f) A → G.members f ⊆ A)
    (hConn : ∀ u ∈ A, G.conn (openOfCount κK) x₀ u) :
    clusterSet G κK ⟦x₀⟧ = A := by
  ext w
  rw [mem_clusterSet_iff]
  refine ⟨fun hw => Network.mem_of_conn (W := (A : Set V)) ?_ hw hx, hConn w⟩
  intro f hf a ha haA b hb
  exact hCl f ((openOfCount_apply _ _).mp hf) (not_disjoint_iff.mpr ⟨a, ha, haA⟩) hb

variable [DecidableEq V] [DecidableEq E]

/-- The run started from the seed vertices, before projecting to the output counts. -/
noncomputable abbrev seededScan (G : Network V E) (r : E → ℝ) (e₀ : E) (W : ℕ → ℝ) (t : ℕ) :=
  scanIter G r t ((∅, G.members e₀, 0), W)

variable [Fintype E]

/-- The first padding state also satisfies phase one, and is reached by `card E` steps. -/
theorem exists_seededScan_stop (G : Network V E) (r : E → ℝ) (e₀ : E) (W : ℕ → ℝ) :
    ∃ t ≤ Fintype.card E, PhaseOne G (seededScan G r e₀ W t).1 ∧
      PhaseTwo G (seededScan G r e₀ W t).1 := by
  classical
  let x : ScanState V E × (ℕ → ℝ) := ((∅, G.members e₀, 0), W)
  have hu : (scanIter G r (Fintype.card E) x).1.1 = univ := by
    rcases scanIter_card G r x (Fintype.card E) with h | h
    · exact eq_univ_of_card _ (le_antisymm (card_le_univ _) h)
    · exact h
  have hlast : PhaseTwo G (scanIter G r (Fintype.card E) x).1 := by
    intro f hf
    rw [hu] at hf
    exact (hf (mem_univ f)).elim
  have hex : ∃ t, PhaseTwo G (scanIter G r t x).1 := ⟨_, hlast⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hlast, ?_, Nat.find_spec hex⟩
  exact phaseOne_iter G e₀ _ (fun _ ht => Nat.find_min hex ht) _ le_rfl

omit [DecidableEq E] in
/-- At the boundary of the phases the scanned edges are exactly the incident edges. -/
theorem incEdges_eq_of_phases {G : Network V E} {τ : ScanState V E} (h₁ : PhaseOne G τ)
    (h₂ : PhaseTwo G τ) : incEdges G τ.2.1 = τ.1 := by
  ext f
  rw [mem_incEdges]
  exact ⟨fun hm => by_contra fun hf => hm (h₂ f hf), h₁ f⟩

variable [Fintype V]

/-- Identify the seeded incident rate using any description of the seeded cluster. -/
theorem seededRate_eq_sum (G : Network V E) (r : E → ℝ) {e₀ : E}
    (hne : (G.members e₀).Nonempty) (K : E → ℕ) (A : Finset V)
    (hA : clusterSet G (Function.update K e₀ (K e₀ + 1)) ⟦hne.choose⟧ = A) :
    seededRate G r e₀ K = ∑ f ∈ incEdges G A, r f := by
  rw [seededRate, dite_eq_left hne, clusterRate, hA]

/-- The seeded count includes one additional atom on the seed edge. -/
theorem seededAtoms_eq_sum (G : Network V E) {e₀ : E} (hne : (G.members e₀).Nonempty)
    (K : E → ℕ) (A : Finset V)
    (hA : clusterSet G (Function.update K e₀ (K e₀ + 1)) ⟦hne.choose⟧ = A)
    (he₀ : e₀ ∈ incEdges G A) : seededAtoms G e₀ K = (∑ f ∈ incEdges G A, K f) + 1 := by
  rw [seededAtoms, dite_eq_left hne, clusterAtoms, hA, sum_update_of_mem he₀,
    sdiff_singleton_eq_erase, ← add_sum_erase _ K he₀, add_right_comm]

/-- At any transition from exploration to padding, the elapsed length and the recorded
count plus one give the final seeded rate and size. -/
theorem seededScan_stop_eq (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {W : ℕ → ℝ} (hW : GoodSeq W) {e₀ : E} (hne : (G.members e₀).Nonempty)
    {t : ℕ} (ht : t ≤ Fintype.card E) (h₁ : PhaseOne G (seededScan G r e₀ W t).1)
    (h₂ : PhaseTwo G (seededScan G r e₀ W t).1) :
    seededRate G r e₀ (scanKOut G r e₀ W) = ∑ f ∈ (seededScan G r e₀ W t).1.1, r f ∧
    seededAtoms G e₀ (scanKOut G r e₀ W) =
      (∑ f ∈ (seededScan G r e₀ W t).1.1, (seededScan G r e₀ W t).1.2.2 f) + 1 := by
  let x : ScanState V E × (ℕ → ℝ) := ((∅, G.members e₀, 0), W)
  let τ := (scanIter G r t x).1
  let σ := (scanIter G r (Fintype.card E) x).1
  obtain ⟨-, hA, -, hK⟩ := phaseTwo_iter G r x t h₂ (Fintype.card E - t)
  rw [Nat.add_sub_of_le ht] at hA hK
  obtain ⟨hZ, hSeed, hConn, -, hCl, -⟩ := scanInv_iter G hW hr e₀ hne.choose_spec (Fintype.card E)
  have hx : hne.choose ∈ σ.2.1 := hSeed hne.choose_spec
  have hcluster : clusterSet G (Function.update σ.2.2 e₀ (σ.2.2 e₀ + 1)) ⟦hne.choose⟧ = σ.2.1 := by
    refine clusterSet_seed_eq G _ hx ?_ hConn
    intro f hpos hm
    by_cases hf : f = e₀
    · subst f
      exact hSeed
    rw [Function.update_of_ne hf] at hpos
    exact hCl f (by_contra fun h => hpos.ne' (hZ f h)) hpos hm
  have he : e₀ ∈ incEdges G σ.2.1 :=
    mem_incEdges.mpr (not_disjoint_iff.mpr ⟨hne.choose, hne.choose_spec, hx⟩)
  have hi : incEdges G σ.2.1 = τ.1 :=
    (congrArg (incEdges G) hA).trans (incEdges_eq_of_phases h₁ h₂)
  refine ⟨(seededRate_eq_sum G r hne _ _ hcluster).trans ?_,
    (seededAtoms_eq_sum G hne _ _ hcluster he).trans ?_⟩
  · exact sum_congr hi fun _ _ => rfl
  · rw [hi]
    exact congrArg (· + 1) (sum_congr rfl hK)

/-- The number of arrivals by the end of exploration counts every atom except the seed. -/
theorem seededAtoms_eq_countIn_add_one (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {W : ℕ → ℝ} (hW : GoodSeq W) {e₀ : E} (hne : (G.members e₀).Nonempty) :
    seededAtoms G e₀ (scanKOut G r e₀ W) =
      countIn (seededRate G r e₀ (scanKOut G r e₀ W)) W + 1 := by
  obtain ⟨t, ht, h₁, h₂⟩ := exists_seededScan_stop G r e₀ W
  obtain ⟨hI, hy⟩ := seededScan_stop_eq G hr hW hne ht h₁ h₂
  rw [hy, hI]
  exact congrArg (· + 1) (scanInv_iter G hW hr e₀ hne.choose_spec t).2.2.2.2.2.2.symm

/-- The incident rate lies between the arrivals just before and just after exploration. -/
theorem scan_bracket (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) {W₀ : ℕ → ℝ}
    (hW₀ : GoodSeq W₀) (e₀ : E) (hne : (G.members e₀).Nonempty) :
    1 ≤ seededAtoms G e₀ (scanKOut G r e₀ W₀) ∧
      waitSum (seededAtoms G e₀ (scanKOut G r e₀ W₀) - 1) W₀ ≤
        seededRate G r e₀ (scanKOut G r e₀ W₀) ∧
      seededRate G r e₀ (scanKOut G r e₀ W₀) ≤
        waitSum (seededAtoms G e₀ (scanKOut G r e₀ W₀)) W₀ := by
  have hI := (seededRate_mem G hr e₀ (scanKOut G r e₀ W₀)).1
  obtain ⟨hl, hu⟩ := (countIn_eq_iff hW₀ hI _).mp rfl
  rw [seededAtoms_eq_countIn_add_one G hr hW₀ hne, Nat.add_sub_cancel]
  exact ⟨Nat.succ_pos _, hl, hu.le⟩

/-- Couple the seeded incident rate and atom count to unit-rate exponential waits, retaining
both their joint Poisson law and the almost sure arrival-time bracket. -/
theorem exists_seeded_scan_coupling (G : Network V E) (_hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) {r : E → ℝ} (hr : ∀ e, 0 < r e) :
    ∃ (I_scan : E → (ℕ → ℝ) → ℝ) (y_scan : E → (ℕ → ℝ) → ℕ),
      (∀ e, Measurable (I_scan e)) ∧ (∀ e, Measurable (y_scan e)) ∧
      (∀ e, ∀ᵐ W ∂expSeqLaw 1, 1 ≤ y_scan e W ∧
        waitSum (y_scan e W - 1) W ≤ I_scan e W ∧ I_scan e W ≤ waitSum (y_scan e W) W) ∧
      ∀ (e : E) (φ : ℝ → ℕ → ℝ≥0∞), Measurable (Function.uncurry φ) →
        ∫⁻ W, φ (I_scan e W) (y_scan e W) ∂expSeqLaw 1 =
          ∑' k : E → ℕ, ENNReal.ofReal (poissonWeight 1 r k) *
            φ (seededRate G r e k) (seededAtoms G e k) := by
  have hr₀ : ∀ e, 0 ≤ r e := fun e => (hr e).le
  refine ⟨fun e W => seededRate G r e (scanKOut G r e W),
    fun e W => seededAtoms G e (scanKOut G r e W),
    fun e => (measurable_of_countable (seededRate G r e)).comp (measurable_scanKOut G r e),
    fun e => (measurable_of_countable (seededAtoms G e)).comp (measurable_scanKOut G r e),
    fun e => ?_, fun e φ _ => ?_⟩
  · filter_upwards [ae_goodSeq one_pos] with W hW
    exact scan_bracket G hr₀ hW e (card_pos.mp ((hG2 e).symm ▸ Nat.succ_pos 1))
  · exact lintegral_scanKOut one_pos G hr₀ e fun k => φ (seededRate G r e k) (seededAtoms G e k)

/-! ### Integrating the number of large clusters -/

omit [DecidableEq E] in
open Classical in
/-- Excess at a nonnegative threshold grows at most linearly in the total atom count. -/
theorem polyGrowth_sum_max_sub (G : Network V E) {s : ℝ} (hs : 0 ≤ s) :
    PolyGrowth fun k : E → ℕ =>
      ∑ q : Quotient (G.conn (openOfCount k)), max ((clusterAtoms G k q : ℝ) - s) 0 := by
  refine ⟨Fintype.card V, 1, Nat.cast_nonneg _, fun k => ?_⟩
  have hsum : 0 ≤ ∑ e, (k e : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [abs_of_nonneg (sum_nonneg fun _ _ => le_max_right _ _), pow_one]
  refine (sum_le_card_nsmul _ _ (∑ e, (k e : ℝ)) fun q _ => ?_).trans ?_
  · refine max_le ((sub_le_self _ hs).trans ?_) hsum
    exact_mod_cast clusterAtoms_le G k q
  · rw [card_univ, nsmul_eq_mul]
    exact mul_le_mul (Nat.cast_le.mpr (Fintype.card_quotient_le _))
      (le_add_of_nonneg_left zero_le_one) hsum (Nat.cast_nonneg _)

private theorem antitone_threshold (y : ℝ) :
    Antitone fun s : ℝ => if s ≤ y then (1 : ℝ) else 0 := by
  intro a b hab
  dsimp only
  by_cases h : b ≤ y
  · rw [ite_eq_left h, ite_eq_left (hab.trans h)]
  · rw [ite_eq_right h]
    exact ite_nonneg zero_le_one le_rfl

private theorem integral_threshold (y : ℝ) {a b : ℝ} (h : a ≤ b) :
    (∫ s in a..b, if s ≤ y then (1 : ℝ) else 0) = max (y - a) 0 - max (y - b) 0 := by
  have hind : (fun s : ℝ => if s ≤ y then (1 : ℝ) else 0) =
      (Set.Iic y).indicator (fun _ => (1 : ℝ)) := by
    ext s
    simp only [Set.indicator, Set.mem_Iic]
  rw [hind, intervalIntegral.integral_of_le h, setIntegral_indicator measurableSet_Iic,
    setIntegral_const, Set.Ioc_inter_Iic, Real.volume_real_Ioc, smul_eq_mul, mul_one]
  rcases le_total b y with hy | hy
  · rw [inf_eq_left.mpr hy, max_eq_left (sub_nonneg.mpr h),
      max_eq_left (sub_nonneg.mpr (h.trans hy)), max_eq_left (sub_nonneg.mpr hy),
      sub_sub_sub_cancel_left]
  · rw [inf_eq_right.mpr hy, max_eq_right (sub_nonpos.mpr hy), sub_zero]

omit [DecidableEq E] in
open Classical in
/-- The drop in normalized excess between two thresholds is the integral of the expected
number of large clusters divided by the total rate. -/
theorem excessAtoms_sub_eq_integral_largeClusterCount (G : Network V E) {r : E → ℝ}
    (hr : ∀ e, 0 < r e) {v s₁ s₂ : ℝ} (hv : 0 < v) (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) :
    excessAtoms G r v s₁ - excessAtoms G r v s₂ =
      (∑ e, r e)⁻¹ * ∫ s in s₁..s₂, largeClusterCount G r v s := by
  have hr₀ : ∀ e, 0 ≤ r e := fun e => (hr e).le
  let N := fun (k : E → ℕ) (s : ℝ) => ∑ q : Quotient (G.conn (openOfCount k)),
    if s ≤ (clusterAtoms G k q : ℝ) then (1 : ℝ) else 0
  have hb (k : E → ℕ) (s : ℝ) :
      ‖poissonWeight v r k * N k s‖ ≤ poissonWeight v r k * Fintype.card V := by
    have hw := poissonWeight_nonneg hv.le hr₀ k
    rw [norm_mul, Real.norm_of_nonneg hw]
    refine mul_le_mul_of_nonneg_left ?_ hw
    refine (norm_sum_le_of_le _ (n := fun _ => (1 : ℝ)) fun q _ => ?_).trans ?_
    · split <;> simp
    · rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.mpr (Fintype.card_quotient_le _)
  have hs := (hasSum_poissonWeight v r).summable.mul_right (Fintype.card V : ℝ)
  have hint : HasSum (fun k => ∫ s in s₁..s₂, poissonWeight v r k * N k s)
      (∫ s in s₁..s₂, largeClusterCount G r v s) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => poissonWeight v r k * Fintype.card V) (fun k => ?_)
      (fun k => ae_of_all _ fun s _ => hb k s) (ae_of_all _ fun _ _ => hs)
      intervalIntegrable_const (ae_of_all _ fun s _ => ?_)
    · exact (measurable_const.mul (Finset.measurable_sum _ fun _ _ =>
        (antitone_threshold _).measurable)).aestronglyMeasurable
    · exact (Summable.of_norm_bounded hs fun k => hb k s).hasSum
  have h₁ := summable_poissonWeight_mul_of_polyGrowth hv.le hr₀ (polyGrowth_sum_max_sub G hs₁.le)
  have h₂ := summable_poissonWeight_mul_of_polyGrowth hv.le hr₀
    (polyGrowth_sum_max_sub G (hs₁.le.trans hs₁₂))
  unfold excessAtoms
  rw [← mul_sub]
  refine congrArg ((∑ e, r e)⁻¹ * ·) (HasSum.unique ?_ hint)
  refine (h₁.hasSum.sub h₂.hasSum).congr_fun fun k => ?_
  dsimp only [Pi.sub_apply, N]
  rw [← mul_sub, ← sum_sub_distrib, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun _ _ => (antitone_threshold _).intervalIntegrable)]
  exact congrArg (poissonWeight v r k * ·)
    (sum_congr rfl fun q _ => integral_threshold _ hs₁₂)

end Percolation.CrossingRate

/-! ### Finite prefixes decide seeded size thresholds -/

open Finset ProbabilityTheory

namespace Percolation.CrossingRate

variable {V E : Type*} {W₁ W₂ : ℕ → ℝ} {n : ℕ}

/-- The two arrivals bracketing `L` belong to the common prefix if fewer than `n` arrivals
have occurred by `L`. -/
private theorem countIn_eq_of_prefix (h₁ : GoodSeq W₁) (h₂ : GoodSeq W₂)
    (hag : ∀ i < n, W₁ i = W₂ i) {L : ℝ} (hL : 0 ≤ L) (hlt : countIn L W₁ < n) :
    countIn L W₁ = countIn L W₂ := by
  have hT (j : ℕ) (hj : j ≤ n) : waitSum j W₁ = waitSum j W₂ :=
    sum_congr rfl fun i hi => hag i ((mem_range.mp hi).trans_le hj)
  symm
  rw [countIn_eq_iff h₂ hL, ← hT _ hlt.le, ← hT _ hlt]
  exact (countIn_eq_iff h₁ hL _).mp rfl

variable [DecidableEq V] [DecidableEq E] {G : Network V E} {r : E → ℝ}

/-- The total recorded count cannot decrease in a scan step. -/
private theorem scanStep_sum_le (G : Network V E) (r : E → ℝ) (τ : ScanState V E) (W : ℕ → ℝ) :
    τ.1.sum τ.2.2 ≤ (scanStep G r τ W).1.1.sum (scanStep G r τ W).1.2.2 := by
  obtain ⟨S, A, K⟩ := τ
  cases hp : scanPick G S A with
  | none => rw [scanStep_of_pick_none W hp]
  | some e =>
    rw [scanStep_of_pick_some W hp, sum_scanUpd_counts (scanPick_notMem hp)]
    exact Nat.le_add_left _ _

/-- From the same state the next edge is the same. If its right endpoint precedes the
first unshared arrival, subtracting the previous total gives the same new edge count. -/
private theorem scanStep_eq_of_prefix (hr : ∀ e, 0 ≤ r e) (h₁ : GoodSeq W₁) (h₂ : GoodSeq W₂)
    (hag : ∀ i < n, W₁ i = W₂ i) {τ : ScanState V E} {U₁ U₂ : ℕ → ℝ}
    (hC₁ : ScanCount r W₁ τ U₁) (hC₂ : ScanCount r W₂ τ U₂)
    (hlt : (scanStep G r τ U₁).1.1.sum (scanStep G r τ U₁).1.2.2 < n) :
    (scanStep G r τ U₁).1 = (scanStep G r τ U₂).1 := by
  obtain ⟨S, A, K⟩ := τ
  cases hp : scanPick G S A with
  | none => rw [scanStep_of_pick_none U₁ hp, scanStep_of_pick_none U₂ hp]
  | some e =>
    rw [scanStep_of_pick_some U₁ hp, sum_scanUpd_counts (scanPick_notMem hp), add_comm] at hlt
    have hL : 0 ≤ ∑ f ∈ S, r f := sum_nonneg fun f _ => hr f
    have hend {W U : ℕ → ℝ} (hW : GoodSeq W) (hC : ScanCount r W (S, A, K) U) :
        countIn ((∑ f ∈ S, r f) + r e) W = (∑ f ∈ S, K f) + countIn (r e) U := by
      obtain ⟨hU, hc⟩ := hC
      dsimp only at hU hc
      rw [countIn_add_eq hW hL (hr e), hc, ← hU]
    have heq := countIn_eq_of_prefix h₁ h₂ hag (add_nonneg hL (hr e))
      ((hend h₁ hC₁).trans_lt hlt)
    rw [hend h₁ hC₁, hend h₂ hC₂] at heq
    rw [scanStep_of_pick_some U₁ hp, scanStep_of_pick_some U₂ hp, Nat.add_left_cancel heq]

/-- As long as fewer than `n` arrivals have been seen, the first `n` waits determine the
whole discrete state, even though they need not determine the residual sequence. -/
theorem seededScan_eq_of_prefix (hr : ∀ e, 0 ≤ r e) {e₀ : E} (hne : (G.members e₀).Nonempty)
    (h₁ : GoodSeq W₁) (h₂ : GoodSeq W₂) (hag : ∀ i < n, W₁ i = W₂ i) (t : ℕ)
    (hlt : (seededScan G r e₀ W₁ t).1.1.sum (seededScan G r e₀ W₁ t).1.2.2 < n) :
    (seededScan G r e₀ W₁ t).1 = (seededScan G r e₀ W₂ t).1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hC {W : ℕ → ℝ} (hW : GoodSeq W) :
        ScanCount r W (seededScan G r e₀ W t).1 (seededScan G r e₀ W t).2 :=
      (scanInv_iter G hW hr e₀ hne.choose_spec t).2.2.2.2.2
    have hstep (W : ℕ → ℝ) : seededScan G r e₀ W (t + 1) =
        scanStep G r (seededScan G r e₀ W t).1 (seededScan G r e₀ W t).2 :=
      scanIter_succ' G r _ _
    rw [hstep] at hlt
    have heq := ih ((scanStep_sum_le G r _ _).trans_lt hlt)
    have hC₂ := hC h₂
    rw [← heq] at hC₂
    rw [hstep, hstep, ← heq]
    exact scanStep_eq_of_prefix hr h₁ h₂ hag (hC h₁) hC₂ hlt

variable [Fintype V] [Fintype E]

/-- Below threshold, the common prefix determines not only the threshold event but the
exact size and incident rate of the seeded component. -/
theorem seeded_eq_of_lt_of_prefix (hr : ∀ e, 0 ≤ r e) {e₀ : E} (hne : (G.members e₀).Nonempty)
    (h₁ : GoodSeq W₁) (h₂ : GoodSeq W₂) (hag : ∀ i < n, W₁ i = W₂ i)
    (hlt : seededAtoms G e₀ (scanKOut G r e₀ W₁) < n + 1) :
    seededAtoms G e₀ (scanKOut G r e₀ W₁) = seededAtoms G e₀ (scanKOut G r e₀ W₂) ∧
    seededRate G r e₀ (scanKOut G r e₀ W₁) = seededRate G r e₀ (scanKOut G r e₀ W₂) := by
  obtain ⟨t, ht, hP, hQ⟩ := exists_seededScan_stop G r e₀ W₁
  obtain ⟨hI, hy⟩ := seededScan_stop_eq G hr h₁ hne ht hP hQ
  rw [hy] at hlt
  have heq := seededScan_eq_of_prefix hr hne h₁ h₂ hag t (Nat.lt_of_succ_lt_succ hlt)
  rw [heq] at hP hQ hI hy
  obtain ⟨hI', hy'⟩ := seededScan_stop_eq G hr h₂ hne ht hP hQ
  exact ⟨hy.trans hy'.symm, hI.trans hI'.symm⟩

/-- Reaching `m` atoms in the seeded component depends only on the first `m - 1` waits. -/
theorem seededAtoms_ge_iff_of_prefix (G : Network V E) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (e₀ : E)
    (hne : (G.members e₀).Nonempty) {m : ℕ} (hm : 2 ≤ m) {W₁ W₂ : ℕ → ℝ}
    (h₁ : GoodSeq W₁) (h₂ : GoodSeq W₂) (hag : ∀ i < m - 1, W₁ i = W₂ i) :
    m ≤ seededAtoms G e₀ (scanKOut G r e₀ W₁) ↔ m ≤ seededAtoms G e₀ (scanKOut G r e₀ W₂) := by
  have hm' : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.le_of_succ_le hm)
  rw [← not_lt, ← not_lt]
  apply not_congr
  constructor
  · intro h
    have heq := seeded_eq_of_lt_of_prefix hr hne h₁ h₂ hag (by rwa [hm'])
    exact heq.1.symm.trans_lt h
  · intro h
    have heq := seeded_eq_of_lt_of_prefix hr hne h₂ h₁ (fun i hi => (hag i hi).symm)
      (by rwa [hm'])
    exact heq.1.symm.trans_lt h

end Percolation.CrossingRate
