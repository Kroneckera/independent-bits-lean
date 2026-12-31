/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.MonitorEdge
public import Percolation.Undecidability.Contact.PortObs

/-!
# From monitored pairs to contact bounds

Each monitor controls leaks at one mark. Triple calibration bounds splits, and the alternating
pair test bounds guard covariance after scaling by the common switch probability.
See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation

/-- The event that port triple `(B i, A i, C i)` is split: some pair among the three is connected,
but not all three are connected. -/
def PortTriple.splitEvent {m : ℕ} {T : Type*} (pt : PortTriple m T) (i : Fin m) :
    Set (Setoid T) :=
  {π | (π (pt.B i) (pt.A i) ∨ π (pt.B i) (pt.C i) ∨ π (pt.A i) (pt.C i)) ∧
    ¬(π (pt.B i) (pt.A i) ∧ π (pt.B i) (pt.C i))}

/-- The event that mark `B i` leaks: its guard `B i ∼ A i` is off, yet `B i` connects to another
mark `B j` (`j ≠ i`) or to some terminal `l ∈ pt.L`. -/
def PortTriple.leakEvent {m : ℕ} {T : Type*} (pt : PortTriple m T) (i : Fin m) :
    Set (Setoid T) :=
  {π | ¬π (pt.B i) (pt.A i) ∧
    ((∃ j : Fin m, j ≠ i ∧ π (pt.B i) (pt.B j)) ∨ (∃ l ∈ pt.L, π (pt.B i) l))}

open scoped Classical in
/-- The guard indicator `1_{B_i ∼ A_i}` on a partition `π`. -/
noncomputable def PortTriple.guardInd {m : ℕ} {T : Type*} (pt : PortTriple m T) (i : Fin m)
    (π : Setoid T) : ℝ :=
  if π (pt.B i) (pt.A i) then 1 else 0

/-- The guard covariance `Cov(G_i, G_j)` under a terminal law `μ`. -/
noncomputable def PortTriple.guardCov {m : ℕ} {T : Type*} [Finite T]
    (pt : PortTriple m T) (μ : Setoid T → ℝ) (i j : Fin m) : ℝ :=
  lawProb μ {π | π (pt.B i) (pt.A i) ∧ π (pt.B j) (pt.A j)} -
    connProb μ (pt.B i) (pt.A i) * connProb μ (pt.B j) (pt.A j)

/-- Total split, leak and covariance budget for a terminal law `μ`. -/
def PortTriple.ContactHyp {m : ℕ} {T : Type*} [Finite T]
    (pt : PortTriple m T) (μ : Setoid T → ℝ) (τ : ℝ) : Prop :=
  (∑ i : Fin m, (lawProb μ (pt.splitEvent i) + lawProb μ (pt.leakEvent i))) +
    ∑ i : Fin m, ∑ j : Fin m with i < j, pt.guardCov μ i j ≤ τ ^ 4

/-- `guardCov` on a network's terminal law equals `bernCov` of the two guard indicators. -/
theorem PortTriple.guardCov_termLaw {m : ℕ} {T V E : Type*} [Finite T] [Fintype E] [DecidableEq E]
    (pt : PortTriple m T) (G : Network V E) (f : T → V) (p : E → ℝ) (i j : Fin m) :
    pt.guardCov (G.termLaw f p) i j =
      bernCov p (fun ω => pt.guardInd i (G.termPartition f ω))
        (fun ω => pt.guardInd j (G.termPartition f ω)) := by
  classical
  rw [PortTriple.guardCov, bernCov, lawProb_termLaw, connProb_termLaw, connProb_termLaw,
    bernProb_def, bernProb_def, bernProb_def]
  refine congrArg₂ (· - ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
  · refine bernExp_congr p fun ω => ?_
    simp only [PortTriple.guardInd, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      Network.termPartition_apply]
    by_cases hi : G.conn ω (f (pt.B i)) (f (pt.A i)) <;>
      by_cases hj : G.conn ω (f (pt.B j)) (f (pt.A j)) <;> simp [hi, hj]
  · refine bernExp_congr p fun ω => ?_
    simp only [PortTriple.guardInd, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      Network.termPartition_apply]
  · refine bernExp_congr p fun ω => ?_
    simp only [PortTriple.guardInd, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      Network.termPartition_apply]

/-! ### Monitor data and pair-probability tests -/

/-- A `PortTriple` extended with one monitor `z i` per port, a common switch mark `U`, and its
monitor `w`, all fresh and pairwise distinct. -/
structure PortMonitorData (m : ℕ) (T : Type*) extends PortTriple m T where
  /-- Monitor terminal for port `i`. -/
  z : Fin m → T
  /-- Common switch mark `U`. -/
  U : T
  /-- Monitor terminal `w` for the switch `U` at `A 0`. -/
  w : T
  /-- Port monitors are pairwise distinct. -/
  injective_z : z.Injective
  /-- Port monitors are distinct from marks, sockets, witnesses, `L`, `U`, `w`. -/
  disjoint_zB : ∀ i j, z i ≠ B j
  disjoint_zA : ∀ i j, z i ≠ A j
  disjoint_zC : ∀ i j, z i ≠ C j
  notMem_L_z : ∀ i, z i ∉ L
  ne_zU : ∀ i, z i ≠ U
  ne_zw : ∀ i, z i ≠ w
  /-- `U` and `w` are distinct from each other, from all triples, and from `L`. -/
  ne_UB : ∀ i, U ≠ B i
  ne_UA : ∀ i, U ≠ A i
  ne_UC : ∀ i, U ≠ C i
  notMem_L_U : U ∉ L
  ne_wB : ∀ i, w ≠ B i
  ne_wA : ∀ i, w ≠ A i
  ne_wC : ∀ i, w ≠ C i
  notMem_L_w : w ∉ L
  ne_Uw : U ≠ w

/-- The set of all tested nonmonitor terminals: all port triples, `L`, and `U`. -/
def PortMonitorData.testedSet {m : ℕ} {T : Type*} [DecidableEq T]
    (pm : PortMonitorData m T) : Finset T :=
  (univ.image pm.B) ∪ (univ.image pm.A) ∪ (univ.image pm.C) ∪ pm.L ∪ {pm.U}

/-- The monitor test `M(B, A, z)` at tolerance `δ` over a finite set `S` of tested terminals. -/
def MonitorTest {T : Type*} [Finite T] (μ : Setoid T → ℝ) (B A z : T)
    (S : Finset T) (δ : ℝ) : Prop :=
  0 < connProb μ z B - connProb μ z A * connProb μ B A ∧
    ∀ v ∈ S, v ≠ A → v ≠ B →
      (1 - connProb μ B A) * (connProb μ z v - connProb μ z A * connProb μ A v) ≤
        δ * (connProb μ z B - connProb μ z A * connProb μ B A)

/-- The pair-probability tests with parameter `δ > 0`,
using `q = connProb μ pm.U (pm.A ⟨0, hm⟩)` and `t i = connProb μ (pm.B i) (pm.A i)`. -/
def PortMonitorData.PairTests {m : ℕ} (hm : 0 < m) {T : Type*} [Finite T] [DecidableEq T]
    (pm : PortMonitorData m T) (μ : Setoid T → ℝ) (δ : ℝ) : Prop :=
  let q := connProb μ pm.U (pm.A ⟨0, hm⟩)
  let t : Fin m → ℝ := fun i => connProb μ (pm.B i) (pm.A i)
  0 < q ∧
    MonitorTest μ pm.U (pm.A ⟨0, hm⟩) pm.w pm.testedSet δ ∧
    (∀ i : Fin m, MonitorTest μ (pm.B i) (pm.A i) (pm.z i) pm.testedSet δ) ∧
    (∀ i : Fin m,
      |connProb μ (pm.B i) (pm.C i) - t i| ≤ δ ∧
      |connProb μ (pm.A i) (pm.C i) - t i| ≤ δ ∧
      |connProb μ pm.U (pm.A i) - q| ≤ δ ∧
      |connProb μ pm.U (pm.B i) - q * t i| ≤ δ) ∧
    (∀ i j : Fin m, i < j →
      connProb μ (pm.A i) (pm.A j) - connProb μ (pm.A i) (pm.B j) -
        connProb μ (pm.B i) (pm.A j) + connProb μ (pm.B i) (pm.B j) ≤
          q * (1 - t i) * (1 - t j) + δ)

/-- A monitor test `M(B, A, z)` on a law `μ ∈ closure (hyperLaws T)` bounds the leak probability
`Pr(B ∼ v, B ≁ A)` by `δ` for every tested `v ≠ A, B`. -/
theorem lawProb_leak_le_of_monitorTest {T : Type*} [Finite T] {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (hyperLaws T)) {B A z : T} {S : Finset T} {δ : ℝ}
    (hM : MonitorTest μ B A z S δ) {v : T} (hv : v ∈ S) (hvA : v ≠ A) (hvB : v ≠ B) :
    lawProb μ {π | π B v ∧ ¬π B A} ≤ δ := by
  rw [← siteLaws_eq_hyperLaws] at hμ
  exact monitor_leak_le_of_twoAnchor hμ B A z v hM.1 (hM.2 v hv hvA hvB)

section Soundness

variable {m : ℕ} {T : Type*} [Finite T] [DecidableEq T] {pm : PortMonitorData m T}
  {μ : Setoid T → ℝ} {δ : ℝ} {hm : 0 < m}

private theorem portLeak_le (hμ : μ ∈ closure (hyperLaws T)) (hδ : 0 ≤ δ)
    (ht : pm.PairTests hm μ δ) (i : Fin m) :
    lawProb μ (pm.toPortTriple.leakEvent i) ≤ (m + pm.L.card : ℝ) * δ := by
  classical
  have hnn := nonneg_of_mem_closure (closure_mono (hyperLaws_subset_finiteImageLaws T) hμ)
  let bad (v : T) : Set (Setoid T) := {π | π (pm.B i) v ∧ ¬π (pm.B i) (pm.A i)}
  let mark (j : Fin m) := if j = i then (∅ : Set (Setoid T)) else bad (pm.B j)
  have hmark (j : Fin m) : lawProb μ (mark j) ≤ δ := by
    by_cases h : j = i
    · simpa [mark, h, lawProb_empty] using hδ
    rw [show mark j = bad (pm.B j) from ite_eq_right h]
    exact lawProb_leak_le_of_monitorTest hμ (ht.2.2.1 i)
      (by simp [PortMonitorData.testedSet]) (pm.disjoint_BA j i) (fun eq => h (pm.injective_B eq))
  have hext (l : pm.L) : lawProb μ (bad l.val) ≤ δ := by
    by_cases h : l.val = pm.A i
    · rw [show bad l.val = ∅ by ext π; simp [bad, h], lawProb_empty]
      exact hδ
    exact lawProb_leak_le_of_monitorTest hμ (ht.2.2.1 i)
      (by simp [PortMonitorData.testedSet, l.property]) h
      (fun he => pm.notMem_L_B i (he ▸ l.property))
  have hs : pm.toPortTriple.leakEvent i ⊆ (⋃ j, mark j) ∪ ⋃ l : pm.L, bad l.val := by
    rintro π ⟨hoff, ⟨j, hji, hb⟩ | ⟨l, hl, hb⟩⟩
    · exact .inl (Set.mem_iUnion.mpr ⟨j, by simp [mark, hji, bad, hb, hoff]⟩)
    · exact .inr (Set.mem_iUnion.mpr ⟨⟨l, hl⟩, hb, hoff⟩)
  refine (lawProb_mono hnn hs).trans ((lawProb_union_le hnn _ _).trans ?_)
  rw [add_mul]
  refine add_le_add ((lawProb_iUnion_le hnn mark).trans ?_)
    ((lawProb_iUnion_le hnn fun l : pm.L => bad l.val).trans ?_)
  · simpa using sum_le_sum (s := univ) fun j _ => hmark j
  · simpa using sum_le_sum (s := univ) fun l _ => hext l

private theorem portSplit_le (hμ : μ ∈ closure (hyperLaws T)) (ht : pm.PairTests hm μ δ)
    (i : Fin m) : lawProb μ (pm.toPortTriple.splitEvent i) ≤ 8 * δ := by
  classical
  have hnn := nonneg_of_mem_closure (closure_mono (hyperLaws_subset_finiteImageLaws T) hμ)
  set t : Fin m → ℝ := fun i => connProb μ (pm.B i) (pm.A i)
  have hcal := ht.2.2.2.1
  have hmemC : ∀ j, pm.C j ∈ pm.testedSet := fun j => by simp [PortMonitorData.testedSet]
  have hleak_v : ∀ (i : Fin m) (v : T), v ∈ pm.testedSet → v ≠ pm.A i → v ≠ pm.B i →
      lawProb μ {π | π (pm.B i) v ∧ ¬π (pm.B i) (pm.A i)} ≤ δ := fun i v hv hvA hvB =>
    lawProb_leak_le_of_monitorTest hμ (ht.2.2.1 i) hv hvA hvB
  have hBC_leak : lawProb μ {π | π (pm.B i) (pm.C i) ∧ ¬π (pm.B i) (pm.A i)} ≤ δ :=
    hleak_v i (pm.C i) (hmemC i) (pm.disjoint_AC i i).symm (pm.disjoint_BC i i).symm
  have htriple : connProb μ (pm.B i) (pm.C i) - δ ≤
      lawProb μ {π | π (pm.B i) (pm.A i) ∧ π (pm.B i) (pm.C i)} := by
    have hu : {π : Setoid T | π (pm.B i) (pm.C i)} =
        {π | π (pm.B i) (pm.A i) ∧ π (pm.B i) (pm.C i)} ∪
        {π | π (pm.B i) (pm.C i) ∧ ¬π (pm.B i) (pm.A i)} := by
      ext π; simp only [Set.mem_ofPred_eq, Set.mem_union]
      by_cases h : π (pm.B i) (pm.A i) <;> tauto
    have hdisj : Disjoint {π : Setoid T | π (pm.B i) (pm.A i) ∧ π (pm.B i) (pm.C i)}
        {π | π (pm.B i) (pm.C i) ∧ ¬π (pm.B i) (pm.A i)} :=
      Set.disjoint_left.2 fun _ ⟨h, _⟩ ⟨_, hn⟩ => hn h
    have heq := congrArg (lawProb μ) hu
    rw [lawProb_union μ hdisj] at heq
    rw [connProb_def]
    linarith
  have hcal_i := hcal i
  have hBC_ge : t i - δ ≤ connProb μ (pm.B i) (pm.C i) := by
    have := (abs_le.1 hcal_i.1).1; dsimp only [t] at *; linarith
  have hBC_le : connProb μ (pm.B i) (pm.C i) ≤ t i + δ := by
    have := (abs_le.1 hcal_i.1).2; dsimp only [t] at *; linarith
  have hAC_le : connProb μ (pm.A i) (pm.C i) ≤ t i + δ := by
    have := (abs_le.1 hcal_i.2.1).2; dsimp only [t] at *; linarith
  -- Indicator inequality: `1_{split} ≤ 1_{BA} + 1_{BC} + 1_{AC} - 3 * 1_{triple}`
  have hind : lawProb μ (pm.toPortTriple.splitEvent i) ≤
      connProb μ (pm.B i) (pm.A i) + connProb μ (pm.B i) (pm.C i) +
      connProb μ (pm.A i) (pm.C i) -
      3 * lawProb μ {π | π (pm.B i) (pm.A i) ∧ π (pm.B i) (pm.C i)} := by
    simp only [lawProb_def, connProb_def, PortTriple.splitEvent, mul_sum, ← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_le_sum fun π _ => ?_
    have hμ_nn := hnn π
    by_cases h1 : π (pm.B i) (pm.A i) <;> by_cases h2 : π (pm.B i) (pm.C i) <;>
      by_cases h3 : π (pm.A i) (pm.C i)
    · simp [h1, h2, h3]; linarith
    · exact absurd (π.trans' (π.symm' h1) h2) h3
    · exact absurd (π.trans' h1 h3) h2
    · simp [h1, h2, h3]
    · exact absurd (π.trans' h2 (π.symm' h3)) h1
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
  linarith

private theorem alternating_guard_le (hμ : μ ∈ closure (hyperLaws T)) (hδ0 : 0 ≤ δ)
    (ht : pm.PairTests hm μ δ) (i j : Fin m) (hij : i < j) :
    lawProb μ {π | ¬π (pm.B i) (pm.A i) ∧ ¬π (pm.B j) (pm.A j) ∧ π (pm.A i) (pm.A j)} ≤
      connProb μ pm.U (pm.A ⟨0, hm⟩) * (1 - connProb μ (pm.B i) (pm.A i)) *
        (1 - connProb μ (pm.B j) (pm.A j)) + 5 * δ := by
  classical
  have hnn := nonneg_of_mem_closure (closure_mono (hyperLaws_subset_finiteImageLaws T) hμ)
  have halt := ht.2.2.2.2
  have hMB := ht.2.2.1
  have hmemB : ∀ i, pm.B i ∈ pm.testedSet := fun i => by
    simp [PortMonitorData.testedSet]
  have hmemA : ∀ i, pm.A i ∈ pm.testedSet := fun i => by
    simp [PortMonitorData.testedSet]
  have hleak_v : ∀ (i : Fin m) (v : T), v ∈ pm.testedSet → v ≠ pm.A i → v ≠ pm.B i →
      lawProb μ {π | π (pm.B i) v ∧ ¬π (pm.B i) (pm.A i)} ≤ δ := fun i v hv hvA hvB =>
    lawProb_leak_le_of_monitorTest hμ (hMB i) hv hvA hvB
  have hneij : i ≠ j := ne_of_lt hij
  have hAiBj_leak : lawProb μ {π | π (pm.B j) (pm.A i) ∧ ¬π (pm.B j) (pm.A j)} ≤ δ :=
    hleak_v j (pm.A i) (hmemA i) (fun h => hneij (pm.injective_A h)) (pm.disjoint_BA j i).symm
  have hBiAj_leak : lawProb μ {π | π (pm.B i) (pm.A j) ∧ ¬π (pm.B i) (pm.A i)} ≤ δ :=
    hleak_v i (pm.A j) (hmemA j) (fun h => hneij.symm (pm.injective_A h)) (pm.disjoint_BA i j).symm
  have hpw : lawProb μ {π | ¬π (pm.B i) (pm.A i) ∧ ¬π (pm.B j) (pm.A j) ∧
        π (pm.A i) (pm.A j)} ≤
      (connProb μ (pm.A i) (pm.A j) - connProb μ (pm.A i) (pm.B j) -
        connProb μ (pm.B i) (pm.A j) + connProb μ (pm.B i) (pm.B j)) +
      lawProb μ {π | π (pm.B j) (pm.A i) ∧ ¬π (pm.B j) (pm.A j)} +
      lawProb μ {π | π (pm.B i) (pm.A j) ∧ ¬π (pm.B i) (pm.A i)} := by
    simp only [lawProb_def, connProb_def, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun π _ => ?_
    have hμ_nn := hnn π
    have hAB' : π (pm.B j) (pm.A i) ↔ π (pm.A i) (pm.B j) := Setoid.comm' π
    by_cases hGi : π (pm.B i) (pm.A i)
    · have hi (x) : π (pm.B i) x ↔ π (pm.A i) x :=
        ⟨fun h => π.trans' (π.symm' hGi) h, π.trans' hGi⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hGi, not_true, false_and, and_false,
        ite_false, hi]
      split_ifs <;> linarith only [hμ_nn]
    by_cases hGj : π (pm.B j) (pm.A j)
    · have hj (x) : π x (pm.B j) ↔ π x (pm.A j) :=
        ⟨fun h => π.trans' h hGj, fun h => π.trans' h (π.symm' hGj)⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hGj, not_true, false_and, and_false,
        ite_false, hj, sub_self, sub_add_cancel, zero_add]
      split_ifs <;> linarith only [hμ_nn]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hGi, hGj, hAB', not_false_eq_true,
      true_and, and_true]
    split_ifs <;> linarith only [hμ_nn]
  linear_combination hpw + halt i j hij + hAiBj_leak + hBiAj_leak + 2 * hδ0

private theorem lawProb_sdiff_eq_sub {Ω : Type*} [Fintype Ω] (ν : Ω → ℝ) (A B : Set Ω) :
    lawProb ν (A \ B) = lawProb ν A - lawProb ν (A ∩ B) := by
  rw [eq_sub_iff_add_eq, ← lawProb_union ν Set.disjoint_sdiff_inter, Set.sdiff_union_inter]

-- Calibration and the reverse leak bound control the chance that the switch misses a socket.
private theorem switch_miss_le (hμ : μ ∈ closure (hyperLaws T)) (hδ0 : 0 ≤ δ)
    (ht : pm.PairTests hm μ δ) (k : Fin m) :
    lawProb μ {π | π pm.U (pm.A ⟨0, hm⟩) ∧ ¬π pm.U (pm.A k)} ≤ 2 * δ := by
  let K : Set (Setoid T) := {π | π pm.U (pm.A ⟨0, hm⟩)}
  let A : Set (Setoid T) := {π | π pm.U (pm.A k)}
  have hleak : lawProb μ (A \ K) ≤ δ := by
    by_cases hk : k = ⟨0, hm⟩
    · subst k
      change lawProb μ (K \ K) ≤ δ
      rwa [Set.sdiff_self, lawProb_empty]
    exact lawProb_leak_le_of_monitorTest hμ ht.2.1 (v := pm.A k)
      (by simp [PortMonitorData.testedSet]) (fun h => hk (pm.injective_A h)) (pm.ne_UA k).symm
  have hcal : lawProb μ K - lawProb μ A ≤ δ := (abs_sub_le_iff.mp (ht.2.2.2.1 k).2.2.1).2
  change lawProb μ (K \ A) ≤ 2 * δ
  rw [lawProb_sdiff_eq_sub, Set.inter_comm, ← sub_add_sub_cancel _ (lawProb μ A),
    ← lawProb_sdiff_eq_sub, two_mul]
  exact add_le_add hcal hleak

-- Expand the event that both guards are off inside the switch event `K`.
private theorem scaled_cov_le_of_switch {Ω : Type*} [Fintype Ω] (ν : Ω → ℝ) (K G H : Set Ω)
    (hassoc : lawProb ν K * lawProb ν (G ∩ H) ≤ lawProb ν (K ∩ (G ∩ H)))
    (hG : lawProb ν (K ∩ G) ≤ lawProb ν K * lawProb ν G + 3 * δ)
    (hH : lawProb ν (K ∩ H) ≤ lawProb ν K * lawProb ν H + 3 * δ)
    (hoff : lawProb ν (K ∩ (Gᶜ ∩ Hᶜ)) ≤
      lawProb ν K * (1 - lawProb ν G) * (1 - lawProb ν H) + 9 * δ) :
    lawProb ν K * (lawProb ν (G ∩ H) - lawProb ν G * lawProb ν H) ≤ 15 * δ := by
  rw [← Set.inter_assoc, ← Set.sdiff_eq, ← Set.sdiff_eq, lawProb_sdiff_eq_sub,
    lawProb_sdiff_eq_sub, Set.sdiff_inter_right_comm, lawProb_sdiff_eq_sub,
    Set.inter_right_comm K H G, Set.inter_assoc K G H] at hoff
  linear_combination hassoc + hG + hH + hoff

private theorem guardCov_scaled_le (hμ : μ ∈ closure (hyperLaws T)) (hδ0 : 0 ≤ δ)
    (ht : pm.PairTests hm μ δ) (i j : Fin m) (hij : i < j) :
    connProb μ pm.U (pm.A ⟨0, hm⟩) * pm.toPortTriple.guardCov μ i j ≤ 15 * δ := by
  have hfi := closure_mono (hyperLaws_subset_finiteImageLaws T) hμ
  have hnn := nonneg_of_mem_closure hfi
  let U (k : Fin m) : Set (Setoid T) := {π | π pm.U (pm.A k)}
  let K := U ⟨0, hm⟩
  let G (k : Fin m) : Set (Setoid T) := {π | π (pm.B k) (pm.A k)}
  have hmiss := switch_miss_le hμ hδ0 ht
  have hKG (k : Fin m) : lawProb μ (K ∩ G k) ≤ lawProb μ K * lawProb μ (G k) + 3 * δ := by
    have hsub : K ∩ G k ⊆ {π | π pm.U (pm.B k)} ∪ (K \ U k) := by
      rintro π ⟨hK, hG⟩
      by_cases hU : π pm.U (pm.A k)
      · exact .inl (π.trans' hU (π.symm' hG))
      · exact .inr ⟨hK, hU⟩
    refine (lawProb_mono hnn hsub).trans ((lawProb_union_le hnn _ _).trans ?_)
    rw [show 3 * δ = δ + 2 * δ by rw [← one_add_mul]; norm_num, ← add_assoc]
    exact add_le_add (sub_le_iff_le_add'.mp (abs_le.mp (ht.2.2.2.1 k).2.2.2).2) (hmiss k)
  refine scaled_cov_le_of_switch μ K (G i) (G j) ?_ (hKG i) (hKG j) ?_
  · have hG (k : Fin m) : IsUpperSet (G k) := Setoid.isUpperSet_setOf_rel _ _
    exact lawProb_mul_le_lawProb_inter hfi (Setoid.isUpperSet_setOf_rel _ _) ((hG i).inter (hG j))
  have hsub : K ∩ ((G i)ᶜ ∩ (G j)ᶜ) ⊆
      {π | ¬π (pm.B i) (pm.A i) ∧ ¬π (pm.B j) (pm.A j) ∧ π (pm.A i) (pm.A j)} ∪
      ((K \ U i) ∪ (K \ U j)) := by
    rintro π ⟨hK, hi, hj⟩
    by_cases hUi : π pm.U (pm.A i)
    · by_cases hUj : π pm.U (pm.A j)
      · exact .inl ⟨hi, hj, π.trans' (π.symm' hUi) hUj⟩
      · exact .inr (.inr ⟨hK, hUj⟩)
    · exact .inr (.inl ⟨hK, hUi⟩)
  refine (lawProb_mono hnn hsub).trans ((lawProb_union_le hnn _ _).trans ?_)
  rw [show 9 * δ = 5 * δ + (2 * δ + 2 * δ) by rw [← add_mul, ← add_mul]; norm_num, ← add_assoc]
  exact add_le_add (alternating_guard_le hμ hδ0 ht i j hij)
    ((lawProb_union_le hnn _ _).trans (add_le_add (hmiss i) (hmiss j)))

end Soundness

/-- **Soundness of the monitor tests**: if a law `μ ∈ closure (hyperLaws T)`
passes `pm.PairTests hm μ δ` with `0 ≤ δ` and `δ ≤ q * τ ^ 4 / (40 * n ^ 2)` where
`n = 4 * m + 2 + pm.L.card`, then `pm.toPortTriple.ContactHyp μ τ` holds. -/
theorem PortMonitorData.contactHyp_of_pairTests {m : ℕ} (hm : 0 < m) {T : Type*}
    [Finite T] [DecidableEq T] (pm : PortMonitorData m T) {μ : Setoid T → ℝ}
    (hμ : μ ∈ closure (hyperLaws T)) {δ τ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ connProb μ pm.U (pm.A ⟨0, hm⟩) * τ ^ 4 / (40 * ((4 * m + 2 + pm.L.card : ℕ) : ℝ) ^ 2))
    (hT : pm.PairTests hm μ δ) :
    pm.toPortTriple.ContactHyp μ τ := by
  classical
  have hfi : μ ∈ closure (finiteImageLaws (Setoid T)) :=
    closure_mono (hyperLaws_subset_finiteImageLaws T) hμ
  have hnn : ∀ π, 0 ≤ μ π := PosetLaws.Laws.nonneg_of_mem_closure hfi
  have hsum : ∑ π, μ π = 1 := PosetLaws.Laws.sum_eq_one_of_mem_closure hfi
  set q := connProb μ pm.U (pm.A ⟨0, hm⟩)
  set t : Fin m → ℝ := fun i => connProb μ (pm.B i) (pm.A i)
  have hq_pos := hT.1
  have hleak_i := portLeak_le hμ hδ0 hT
  have hsplit_i := portSplit_le hμ hT
  have hcov_ij := guardCov_scaled_le hμ hδ0 hT
  have hq_le1 : q ≤ 1 := lawProb_le_one hnn hsum _
  have hsum_sl : ∑ i : Fin m, (lawProb μ (pm.toPortTriple.splitEvent i) +
      lawProb μ (pm.toPortTriple.leakEvent i)) ≤
      (m : ℝ) * (8 + (m : ℝ) + (pm.L.card : ℝ)) * δ := by
    calc ∑ i : Fin m, (lawProb μ (pm.toPortTriple.splitEvent i) +
          lawProb μ (pm.toPortTriple.leakEvent i))
        ≤ ∑ _i : Fin m, ((8 + (m : ℝ) + (pm.L.card : ℝ)) * δ) :=
          sum_le_sum fun i _ => by linarith [hsplit_i i, hleak_i i]
      _ = (m : ℝ) * (8 + (m : ℝ) + (pm.L.card : ℝ)) * δ := by simp [mul_assoc]
  have hsum_cov : q * ∑ i : Fin m, ∑ j : Fin m with i < j, pm.toPortTriple.guardCov μ i j ≤
      (m : ℝ) * (m : ℝ) * (15 * δ) := by
    rw [mul_sum]
    calc ∑ i : Fin m, q * ∑ j : Fin m with i < j, pm.toPortTriple.guardCov μ i j
        = ∑ i : Fin m, ∑ j : Fin m with i < j, q * pm.toPortTriple.guardCov μ i j :=
          sum_congr rfl fun i _ => mul_sum ..
      _ ≤ ∑ i : Fin m, ∑ _j : Fin m with i < _j, (15 * δ) :=
          sum_le_sum fun i _ => sum_le_sum fun j hj => hcov_ij i j (mem_filter.1 hj).2
      _ ≤ ∑ _i : Fin m, ((m : ℝ) * (15 * δ)) := by
          refine sum_le_sum fun i _ => ?_
          rw [sum_const, nsmul_eq_mul]
          have hc : (univ.filter fun j : Fin m => i < j).card ≤ m :=
            (card_le_univ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc) (by linarith)
      _ = (m : ℝ) * (m : ℝ) * (15 * δ) := by simp [mul_assoc]
  set n : ℕ := 4 * m + 2 + pm.L.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ_mul : 40 * (n : ℝ) ^ 2 * δ ≤ q * τ ^ 4 := by
    have h40 : (0 : ℝ) < 40 * (n : ℝ) ^ 2 := by positivity
    have h := (le_div_iff₀ h40).1 hδ
    linarith
  -- `q * LHS ≤ q * (m(8 + m + |L|)δ) + m^2 * 15 δ ≤ (24 m^2 + 8 m + m |L|) δ ≤ 40 n^2 δ ≤ q * τ^4`
  have hq_lhs : q * ((∑ i : Fin m, (lawProb μ (pm.toPortTriple.splitEvent i) +
      lawProb μ (pm.toPortTriple.leakEvent i))) +
      ∑ i : Fin m, ∑ j : Fin m with i < j, pm.toPortTriple.guardCov μ i j) ≤ q * τ ^ 4 := by
    have h1 : q * ∑ i : Fin m, (lawProb μ (pm.toPortTriple.splitEvent i) +
        lawProb μ (pm.toPortTriple.leakEvent i)) ≤
        (m : ℝ) * (8 + (m : ℝ) + (pm.L.card : ℝ)) * δ := by
      have hnn1 : 0 ≤ (m : ℝ) * (8 + (m : ℝ) + (pm.L.card : ℝ)) * δ := by positivity
      calc q * _ ≤ q * ((m : ℝ) * (8 + (m : ℝ) + (pm.L.card : ℝ)) * δ) :=
            mul_le_mul_of_nonneg_left hsum_sl hq_pos.le
        _ ≤ 1 * ((m : ℝ) * (8 + (m : ℝ) + (pm.L.card : ℝ)) * δ) :=
            mul_le_mul_of_nonneg_right hq_le1 hnn1
        _ = _ := one_mul _
    have hcoef : (m : ℝ) * (8 + (m : ℝ) + (pm.L.card : ℝ)) + (m : ℝ) * (m : ℝ) * 15 ≤
        40 * (n : ℝ) ^ 2 := by
      have hn_eq : (n : ℝ) = 4 * (m : ℝ) + 2 + (pm.L.card : ℝ) := by
        dsimp [n]; push_cast; ring
      rw [hn_eq]
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have hL0 : (0 : ℝ) ≤ pm.L.card := Nat.cast_nonneg _
      nlinarith only [hm0, hL0]
    have h2 : (m : ℝ) * (8 + (m : ℝ) + (pm.L.card : ℝ)) * δ + (m : ℝ) * (m : ℝ) * (15 * δ) ≤
        40 * (n : ℝ) ^ 2 * δ := by
      rw [← mul_assoc (_ * _) 15, ← add_mul]
      exact mul_le_mul_of_nonneg_right hcoef hδ0
    rw [mul_add]
    exact (add_le_add h1 hsum_cov).trans (h2.trans hδ_mul)
  exact le_of_mul_le_mul_left hq_lhs hq_pos

end Percolation
