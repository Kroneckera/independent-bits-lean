/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.CrossingRate.ClusterMerge
public import Percolation.Giant.CrossingRate.Scan
public import Percolation.Giant.CrossingRate.ScanBracket
public import Percolation.Tools.Probability.HybridArrivalBound
public import Percolation.Tools.Probability.PoissonConvolution

/-!
# The hybrid exploration of a thinned cluster

Slow the first `j` waits and expose an incident edge in both configurations. Until the
first configuration reaches `j` atoms the scan uses only its counts. On reaching `j`,
the remaining waits have unit rate and the two completions can be added. If padding
starts earlier, the test vanishes. See `GUIDE.md` §8, crossing rates.
-/

@[expose] public section

/-! ### Splitting the unread edges of a scan -/

open Finset ProbabilityTheory
open scoped ENNReal

namespace Percolation.CrossingRate

variable {E : Type*} [Fintype E] [DecidableEq E] {r : E → ℝ} {u v : ℝ} {S : Finset E}

/-- Increasing recorded counts increases the expectation of every increasing test of
the completed vector. The same fresh counts can be used in both completions. -/
theorem monotone_tsum_scanWeight (v : ℝ) (r : E → ℝ) (S : Finset E)
    {F : (E → ℕ) → ℝ≥0∞} (hF : Monotone F) :
    Monotone fun k => ∑' κ, scanWeight v r S k κ * F κ := by
  induction S using WellFoundedGT.induction with
  | ind S ih =>
    intro k l hkl
    dsimp only
    by_cases h : ∀ e, e ∈ S
    · rw [eq_univ_of_forall h, tsum_scanWeight_univ, tsum_scanWeight_univ]
      exact hF hkl
    obtain ⟨e, he⟩ := not_forall.mp h
    rw [← tsum_scanWeight_insert he k, ← tsum_scanWeight_insert he l]
    exact tsum_le_tsum fun c => mul_le_mul_right
      (ih (insert e S) (ssubset_insert he)
        (update_le_update_iff.mpr ⟨le_refl c, fun f _ => hkl f⟩)) _

/-- Expectation of a test of two independent completions of the records `k` and `l`
on `S`, with rate multipliers `u` and `v` on the unread edges. -/
noncomputable def scanPairExp (u v : ℝ) (r : E → ℝ) (S : Finset E) (k l : E → ℕ)
    (F : (E → ℕ) → (E → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, scanWeight u r S k a * ∑' b, scanWeight v r S l b * F a b

/-- With no unread edges the pair of records is deterministic. -/
@[simp]
theorem scanPairExp_univ (k l : E → ℕ) (F : (E → ℕ) → (E → ℕ) → ℝ≥0∞) :
    scanPairExp u v r univ k l F = F k l := by
  rw [scanPairExp, tsum_scanWeight_univ, tsum_scanWeight_univ]

/-- A larger second record increases the expectation of a test increasing in the second
vector, with no monotonicity assumption on the first. -/
theorem monotone_scanPairExp_right (u v : ℝ) (r : E → ℝ) (S : Finset E) (k : E → ℕ)
    {F : (E → ℕ) → (E → ℕ) → ℝ≥0∞} (hF : ∀ a, Monotone (F a)) :
    Monotone fun l => scanPairExp u v r S k l F := by
  intro l l' h
  exact tsum_le_tsum fun a => mul_le_mul_right (monotone_tsum_scanWeight v r S (hF a) h) _

/-- Expose the counts of a fresh edge in both completions before reading any other edge. -/
theorem scanPairExp_insert {e : E} (he : e ∉ S) (k l : E → ℕ)
    (F : (E → ℕ) → (E → ℕ) → ℝ≥0∞) :
    scanPairExp u v r S k l F = ∑' a : ℕ, ∑' b : ℕ,
      ENNReal.ofReal (Real.exp (-(u * r e)) * (u * r e) ^ a / a.factorial) *
      ENNReal.ofReal (Real.exp (-(v * r e)) * (v * r e) ^ b / b.factorial) *
        scanPairExp u v r (insert e S) (Function.update k e a) (Function.update l e b) F := by
  unfold scanPairExp
  rw [← tsum_scanWeight_insert he k]
  refine tsum_congr fun a => ?_
  simp_rw [← tsum_scanWeight_insert (v := v) (r := r) he l, mul_assoc,
    ENNReal.tsum_mul_left]
  congr 1
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun b => tsum_congr fun x => tsum_congr fun y => mul_left_comm _ _ _

/-- The sum of two independent completions has the law of a completion at the sum of
the rates, starting from the sum of the recorded vectors. -/
theorem scanPairExp_add (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : ∀ e, 0 ≤ r e) (S : Finset E)
    (k l : E → ℕ) (F : (E → ℕ) → ℝ≥0∞) :
    scanPairExp u v r S k l (fun a b => F (a + b)) =
      ∑' κ, scanWeight (u + v) r S (k + l) κ * F κ := by
  induction S using WellFoundedGT.induction generalizing k l with
  | ind S ih =>
    by_cases h : ∀ e, e ∈ S
    · rw [eq_univ_of_forall h, scanPairExp_univ, tsum_scanWeight_univ]
    obtain ⟨e, he⟩ := not_forall.mp h
    rw [scanPairExp_insert he, ← tsum_scanWeight_insert he (k + l)]
    simp_rw [ih (insert e S) (ssubset_insert he), ← Function.update_add]
    have h := tsum_poisson_add (mul_nonneg hu (hr e)) (mul_nonneg hv (hr e)) fun c =>
      ∑' κ, scanWeight (u + v) r (insert e S) (Function.update (k + l) e c) κ * F κ
    rwa [← add_mul] at h

/-! ### From an empty record to real expectations -/

private theorem scanWeight_empty_ofReal (hv : 0 ≤ v) (hr : ∀ e, 0 ≤ r e)
    {F : (E → ℕ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ k, 0 ≤ F k ∧ F k ≤ C) :
    (∑' k, scanWeight v r ∅ 0 k * ENNReal.ofReal (F k)) = ENNReal.ofReal (poissonExp v r F) ∧
      0 ≤ poissonExp v r F ∧ poissonExp v r F ≤ C := by
  have hg := polyGrowth_of_bdd (f := F) hC fun k =>
    (abs_of_nonneg (hF k).1).trans_le (hF k).2
  refine ⟨?_, poissonExp_nonneg hv hr (fun k => (hF k).1), ?_⟩
  · rw [poissonExp, ENNReal.ofReal_tsum_of_nonneg
      (fun k => mul_nonneg (poissonWeight_nonneg hv hr k) (hF k).1)
      (summable_poissonWeight_mul_of_polyGrowth hv hr hg)]
    refine tsum_congr fun k => ?_
    rw [scanWeight_empty r (fun e => mul_nonneg hv (hr e)),
      ENNReal.ofReal_mul (poissonWeight_nonneg hv hr k)]
  · exact (poissonExp_mono hv hr hg (polyGrowth_of_bdd (f := fun _ => C) hC
      fun _ => (abs_of_nonneg hC).le) (fun k => (hF k).2)).trans_eq (poissonExp_const v r C)

/-- Convert a bounded nonnegative test of two fresh completions to an iterated real
Poisson expectation. -/
theorem scanPairExp_empty_ofReal (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : ∀ e, 0 ≤ r e)
    {F : (E → ℕ) → (E → ℕ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ a b, 0 ≤ F a b ∧ F a b ≤ C) :
    scanPairExp u v r ∅ 0 0 (fun a b => ENNReal.ofReal (F a b)) =
      ENNReal.ofReal (poissonExp u r fun a => poissonExp v r (F a)) := by
  have hinner (a : E → ℕ) := scanWeight_empty_ofReal hv hr hC (hF a)
  unfold scanPairExp
  refine (tsum_congr fun a => congrArg (_ * ·) (hinner a).1).trans ?_
  exact (scanWeight_empty_ofReal hu hr hC fun a => (hinner a).2).1

end Percolation.CrossingRate

/-! ### The rooted scan before padding -/

open Finset ProbabilityTheory
open scoped ENNReal

namespace Percolation.CrossingRate

variable {V E : Type*} {G : Network V E} {x : V} {τ : ScanState V E}

/-- A scan from a single vertex, up to and including the first state with no fresh
incident edge. No seed atom is added. -/
structure RootedScan (G : Network V E) (x : V) (τ : ScanState V E) : Prop where
  /-- Counts are zero outside the scanned set. -/
  zero : ScanZero τ
  /-- The root is active. -/
  root : x ∈ τ.2.1
  /-- Every active vertex is already connected to the root. -/
  conn : ∀ u ∈ τ.2.1, G.conn (openOfCount τ.2.2) x u
  /-- Positive scanned edges cannot lead outside the active set. -/
  closed : ScanClosed G τ
  /-- No padding edge has yet been read. -/
  phase : PhaseOne G τ

/-- A completion dominates the recorded counts if unread counts start at zero. -/
theorem ScanZero.le_of_eqOn (hz : ScanZero τ) {k : E → ℕ}
    (hk : ∀ f ∈ τ.1, k f = τ.2.2 f) : τ.2.2 ≤ k := by
  intro f
  by_cases hf : f ∈ τ.1
  · exact (hk f hf).ge
  · exact (hz f hf).trans_le (Nat.zero_le _)

namespace RootedScan

/-- The initial state has the root as its only active vertex. -/
theorem init (G : Network V E) (x : V) : RootedScan G x (∅, {x}, 0) := by
  refine ⟨fun _ _ => rfl, mem_singleton_self _, ?_, fun f hf => (notMem_empty f hf).elim,
    fun f hf => (notMem_empty f hf).elim⟩
  intro u hu
  rw [mem_singleton.mp hu]

variable [DecidableEq V]

/-- Reading a fresh incident edge preserves the rooted scan invariants for every count. -/
theorem step [DecidableEq E] {S : Finset E} {A : Finset V} {K : E → ℕ} {e : E}
    (h : RootedScan G x (S, A, K)) (he : e ∉ S) (hm : ¬Disjoint (G.members e) A) (c : ℕ) :
    RootedScan G x (scanUpd G S A K e c) := by
  refine ⟨scanZero_step c h.zero he, subset_scanUpd_active S A K e c h.root,
    scanUpd_conn c ?_ ?_, scanClosed_step c h.closed (.inl h.phase) he, phaseOne_step c h.phase hm⟩
  · rw [openOfCount_apply, scanUpd_count_self]
    exact id
  · exact fun u hu => conn_openOfCount_mono G (le_scanUpd_counts c h.zero he) (h.conn u hu)

variable [Fintype V] [Fintype E]

/-- All recorded atoms are in the cluster of the root. -/
theorem sum_le_clusterAtoms (h : RootedScan G x τ) :
    ∑ f ∈ τ.1, τ.2.2 f ≤ clusterAtoms G τ.2.2 ⟦x⟧ := by
  have hA : τ.2.1 ⊆ clusterSet G τ.2.2 ⟦x⟧ := fun u hu =>
    (mem_clusterSet_iff ..).mpr (h.conn u hu)
  exact sum_le_sum_of_subset fun f hf => mem_incEdges.mpr fun hd =>
    h.phase f hf (hd.mono_right hA)

/-- At the onset of padding, every completion has exactly the recorded number of atoms
in the root cluster. -/
theorem clusterAtoms_eq_of_phaseTwo (h : RootedScan G x τ) (h₂ : PhaseTwo G τ) {k : E → ℕ}
    (hk : ∀ f ∈ τ.1, k f = τ.2.2 f) :
    clusterAtoms G k ⟦x⟧ = ∑ f ∈ τ.1, τ.2.2 f := by
  have hA : clusterSet G k ⟦x⟧ = τ.2.1 := by
    refine clusterSet_seed_eq G _ h.root ?_ fun u hu =>
      conn_openOfCount_mono G (h.zero.le_of_eqOn hk) (h.conn u hu)
    intro f hpos hm
    have hf : f ∈ τ.1 := by_contra fun hn => hm (h₂ f hn)
    rw [hk f hf] at hpos
    exact h.closed f hf hpos hm
  rw [clusterAtoms, hA, incEdges_eq_of_phases h.phase h₂]
  exact sum_congr rfl hk

/-- If the first record already reaches the threshold, the cluster test is automatic.
The two completions can then be replaced by one at the combined rate. -/
theorem scanPairExp_of_le [DecidableEq E] (h : RootedScan G x τ) {j : ℕ}
    (hj : j ≤ ∑ f ∈ τ.1, τ.2.2 f) {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (l : E → ℕ) (F : (E → ℕ) → ℝ≥0∞) :
    scanPairExp u v r τ.1 τ.2.2 l
        (fun a b => if j ≤ clusterAtoms G a ⟦x⟧ then F (a + b) else 0) =
      ∑' k, scanWeight (u + v) r τ.1 (τ.2.2 + l) k * F k := by
  refine Eq.trans ?_ (scanPairExp_add hu hv hr τ.1 τ.2.2 l F)
  unfold scanPairExp
  refine tsum_congr fun a => ?_
  by_cases ha : scanWeight u r τ.1 τ.2.2 a = 0
  · rw [ha, zero_mul, zero_mul]
  have hle := h.zero.le_of_eqOn (eqOn_of_scanWeight_ne_zero ha)
  have hja := (hj.trans h.sum_le_clusterAtoms).trans (clusterAtoms_mono G x hle)
  simp only [ite_eq_left hja]

end RootedScan

end Percolation.CrossingRate

/-! ### Coupling a rooted scan to two Poisson configurations -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.CrossingRate

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

section Scan

variable [DecidableEq E] {G : Network V E} {x : V} {r : E → ℝ} {t : ℝ} {j : ℕ}
  {F : (E → ℕ) → ℝ≥0∞} {S : Finset E} {A : Finset V} {K : E → ℕ} {e : E}

/-- If padding starts before the threshold, no continuation can give a nonzero test. -/
private theorem test_scanIter_eq_zero_of_phaseTwo {τ : ScanState V E} (h : RootedScan G x τ)
    (h₂ : PhaseTwo G τ) (hlt : ∑ f ∈ τ.1, τ.2.2 f < j)
    (hF : ∀ k, clusterAtoms G k ⟦x⟧ < j → F k = 0) (n : ℕ) (W : ℕ → ℝ) :
    F (scanIter G r n (τ, W)).1.2.2 = 0 := by
  have hk := (phaseTwo_iter G r (τ, W) 0 h₂ n).2.2.2
  rw [zero_add] at hk
  exact hF _ ((h.clusterAtoms_eq_of_phaseTwo h₂ hk).trans_lt hlt)

omit [Fintype V] in
/-- With fresh unit-rate waits after a pick, only the recorded counts matter for the
expectation. In particular it increases with the count of the pick. -/
private theorem monotone_lintegral_scanUpd (G : Network V E) (hr : ∀ f, 0 ≤ r f)
    (hF : Monotone F) (S : Finset E) (A : Finset V) (K : E → ℕ) (e : E) :
    Monotone fun c => ∫⁻ W, F (scanIter G r (univ \ insert e S).card
      (scanUpd G S A K e c, W)).1.2.2 ∂expSeqLaw 1 := by
  intro a b hab
  have law (c : ℕ) := lintegral_scanIter one_pos G hr F _ (scanUpd G S A K e c) rfl
  exact (law a).trans_le ((monotone_tsum_scanWeight 1 r (insert e S) hF
    (update_le_update_iff'.mpr hab)).trans_eq (law b).symm)

/-- When the first count reaches the budget, the scan keeps both counts on this edge.
The remaining ordinary scan has exactly the law of the sum of the two completions. -/
private theorem lintegral_scanUpd_of_le (hr : ∀ f, 0 ≤ r f) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : RootedScan G x (S, A, K)) (he : e ∉ S) (hm : ¬Disjoint (G.members e) A)
    {a : ℕ} (b : ℕ) (hj : j ≤ a + ∑ f ∈ S, K f) :
    ∫⁻ W, F (scanIter G r (univ \ insert e S).card
        (scanUpd G S A K e (a + b), W)).1.2.2 ∂expSeqLaw 1 =
      scanPairExp (1 - t) t r (insert e S) (Function.update K e a) (Function.update 0 e b)
        (fun k l => if j ≤ clusterAtoms G k ⟦x⟧ then F (k + l) else 0) := by
  have hsum := hj.trans_eq (sum_scanUpd_counts (G := G) (A := A) he a).symm
  have hpair := (h.step he hm a).scanPairExp_of_le hsum hr (sub_nonneg.mpr ht') ht
    (Function.update 0 e b) F
  simp only [scanUpd, sub_add_cancel, ← Function.update_add, add_zero] at hpair
  exact (lintegral_scanIter one_pos G hr F _ (scanUpd G S A K e (a + b)) rfl).trans hpair.symm

/-- With `m` slow waits left, the first completion alone must witness the threshold,
whereas the increasing test can use both configurations. -/
private theorem lintegral_hybrid_scan_le (hr : ∀ f, 0 ≤ r f) (ht : 0 < t) (ht' : t < 1)
    (hF : Monotone F) (hvan : ∀ k, clusterAtoms G k ⟦x⟧ < j → F k = 0)
    (h : RootedScan G x (S, A, K)) {m : ℕ} (hpos : 0 < m) (hs : m + ∑ f ∈ S, K f = j) :
    ∫⁻ W, F (scanIter G r (univ \ S).card ((S, A, K), W)).1.2.2 ∂hybridExpLaw t m ≤
      scanPairExp (1 - t) t r S K 0
        (fun k l => if j ≤ clusterAtoms G k ⟦x⟧ then F (k + l) else 0) := by
  classical
  induction S using WellFoundedGT.induction generalizing A K m with
  | ind S ih =>
    by_cases h₂ : PhaseTwo G (S, A, K)
    · have hlt : ∑ f ∈ S, K f < j := (Nat.lt_add_of_pos_left hpos).trans_eq hs
      simp only [test_scanIter_eq_zero_of_phaseTwo h h₂ hlt hvan, lintegral_zero, zero_le]
    obtain ⟨e, hp⟩ : ∃ e, scanPick G S A = some e := by
      cases hp : scanPick G S A with
      | none => exact (h₂ fun f hf => (hf (scanPick_none_iff.mp hp f)).elim).elim
      | some e => exact ⟨e, rfl⟩
    have he := scanPick_notMem hp
    have hm := scanPick_meets_of_not_phaseTwo hp h₂
    let n := (univ \ insert e S).card
    have hn : (univ \ S).card = n + 1 := by
      unfold n
      rw [sdiff_insert, card_erase_add_one (mem_sdiff.mpr ⟨mem_univ e, he⟩)]
    let Φ := fun c W => F (scanIter G r n (scanUpd G S A K e c, W)).1.2.2
    have hΦ : ∀ c, Measurable (Φ c) := fun c =>
      (measurable_of_countable F).comp (measurable_scanIter_counts G r n _)
    have hstep := lintegral_hybridExpLaw_countIn_shiftAfter_le ht ht' (hr e) m hΦ
      (fun _ _ _ hab => monotone_lintegral_scanUpd G hr hF S A K e hab)
    simp only [hn, scanIter_succ, scanStep_of_pick_some _ hp]
    refine hstep.trans ?_
    rw [scanPairExp_insert he]
    refine tsum_le_tsum fun a => tsum_le_tsum fun b => mul_le_mul_right ?_ _
    by_cases ha : a < m
    · rw [ite_eq_left ha]
      have hnext := h.step he hm a
      have hsum : m - a + ∑ f ∈ (scanUpd G S A K e a).1, (scanUpd G S A K e a).2.2 f = j := by
        rw [sum_scanUpd_counts he, ← add_assoc, Nat.sub_add_cancel ha.le, hs]
      refine (ih (insert e S) (ssubset_insert he) hnext (Nat.sub_pos_of_lt ha) hsum).trans ?_
      refine monotone_scanPairExp_right _ _ _ _ _ ?_ (show 0 ≤ Function.update (0 : E → ℕ) e b
        from zero_le)
      intro k l l' hll
      dsimp only
      split
      · exact hF (add_le_add_right hll k)
      · exact le_rfl
    · rw [ite_eq_right ha, Nat.sub_eq_zero_of_le (not_lt.mp ha), hybridExpLaw_zero]
      exact (lintegral_scanUpd_of_le hr ht.le ht'.le h he hm b
        (hs.ge.trans (Nat.add_le_add_right (not_lt.mp ha) _))).le

end Scan

/-- Transfer a nonnegative test under the hybrid law to the likelihood-weighted integral
under the unit-rate law. -/
private theorem integral_mul_waitSum_eq {t : ℝ} (ht : t < 1) (j : ℕ) {f : (ℕ → ℝ) → ℝ}
    (hf : Measurable f) (h₀ : ∀ W, 0 ≤ f W) :
    ∫ W, f W * ((1 - t) ^ j * Real.exp (t * waitSum j W)) ∂expSeqLaw 1 =
      (∫⁻ W, ENNReal.ofReal (f W) ∂hybridExpLaw t j).toReal := by
  have hm : Measurable fun W => f W * ((1 - t) ^ j * Real.exp (t * waitSum j W)) :=
    hf.mul (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_waitSum j))))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun W => mul_nonneg (h₀ W)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.le) _) (Real.exp_pos _).le))
    hm.aestronglyMeasurable, lintegral_hybridExpLaw_eq ht j
      (Φ := fun W => ENNReal.ofReal (f W)) (ENNReal.measurable_ofReal.comp hf)]
  refine congrArg ENNReal.toReal (lintegral_congr fun W => ?_)
  rw [ENNReal.ofReal_mul (h₀ W), prefixLikelihood, mul_comm (Real.exp _)]

/-- One measurable scan from `u₁` gives the independent Poisson law and works for every
threshold and thinning parameter. Weighting by the likelihood of the first `j` waits costs
at most the two-configuration expectation with the threshold tested on the first one. -/
theorem exists_hybrid_scan_coupling (G : Network V E) (hG : G.IsBond)
    (hG2 : ∀ e, (G.members e).card = 2) {r : E → ℝ} (hr : ∀ e, 0 < r e) (u₁ : V) :
    ∃ (fullGraph : (ℕ → ℝ) → (E → ℕ)),
      Measurable fullGraph ∧
      (∀ (φ : (E → ℕ) → ℝ≥0∞),
        ∫⁻ W, φ (fullGraph W) ∂expSeqLaw 1 =
          ∑' k : E → ℕ, ENNReal.ofReal (poissonWeight 1 r k) * φ k) ∧
      ∀ (W_ext : (E → ℕ) → ℝ) (C : ℝ), (0 ≤ C) → (∀ k, 0 ≤ W_ext k ∧ W_ext k ≤ C) →
        (Monotone W_ext) →
        ∀ (t : ℝ) (j : ℕ), 0 < t → t < 1 → 1 ≤ j →
          (∀ k, clusterAtoms G k (Quotient.mk (G.conn (openOfCount k)) u₁) < j → W_ext k = 0) →
          ∫ W, W_ext (fullGraph W) * ((1 - t) ^ j * Real.exp (t * waitSum j W)) ∂expSeqLaw 1 ≤
            poissonExp (1 - t) r fun k₁ => poissonExp t r fun k₂ =>
              if j ≤ clusterAtoms G k₁ (Quotient.mk (G.conn (openOfCount k₁)) u₁) then
                W_ext (k₁ + k₂)
              else 0 := by
  classical
  -- The rooted exploration does not require the bond restrictions of the statement.
  have _ := hG
  have _ := hG2
  have hr₀ : ∀ e, 0 ≤ r e := fun e => (hr e).le
  let τ : ScanState V E := (∅, {u₁}, 0)
  let N := (univ \ τ.1).card
  let fullGraph := fun W => (scanIter G r N (τ, W)).1.2.2
  have hm : Measurable fullGraph := measurable_scanIter_counts G r N τ
  refine ⟨fullGraph, hm, fun φ => ?_, ?_⟩
  · refine (lintegral_scanIter one_pos G hr₀ φ N τ rfl).trans ?_
    exact tsum_congr fun k => congrArg (· * φ k)
      (scanWeight_empty r (fun e => mul_nonneg zero_le_one (hr₀ e)) k)
  intro W_ext C hC hbd hmon t j ht ht' hj hvan
  let F := fun k => ENNReal.ofReal (W_ext k)
  have hF : Monotone F := fun _ _ h => ENNReal.ofReal_le_ofReal (hmon h)
  have hzero (k) (hk : clusterAtoms G k ⟦u₁⟧ < j) : F k = 0 := by
    simp only [F, hvan k hk, ENNReal.ofReal_zero]
  have hscan := lintegral_hybrid_scan_le hr₀ ht ht' hF hzero (RootedScan.init G u₁) hj
    (by rw [sum_empty, add_zero])
  let g := fun k l => if j ≤ clusterAtoms G k ⟦u₁⟧ then W_ext (k + l) else 0
  have hg (k l) : 0 ≤ g k l ∧ g k l ≤ C := by
    unfold g
    split
    · exact hbd _
    · exact ⟨le_rfl, hC⟩
  have h₁ := sub_nonneg.mpr ht'.le
  have hnonneg := poissonExp_nonneg h₁ hr₀ fun k =>
    poissonExp_nonneg ht.le hr₀ fun l => (hg k l).1
  rw [integral_mul_waitSum_eq ht' j (f := fun W => W_ext (fullGraph W))
    ((measurable_of_countable W_ext).comp hm) (fun W => (hbd _).1)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hnonneg)
  refine hscan.trans_eq ?_
  rw [← scanPairExp_empty_ofReal h₁ ht.le hr₀ hC hg]
  simp only [g, F, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]

end Percolation.CrossingRate
