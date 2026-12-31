/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Nat.Count
public import Percolation.Influence.Trials
public import Percolation.Influence.Uniform.Neighbours

/-!
# Scan bounds

Outline: `GUIDE.md` §11.5. Source: the logarithmic gain for influences, §3, eq. (4).

Couple a base level and lower levels on the bits `E × Fin L`, and scan hyperedges other than `i`
one after another at the base level, with `i` closed: each trial explores the cluster of its seed
in what the earlier ones left (`Percolation.Influence.Trials`).

* **Successes and losses** (`Network.mem_scanSuccess_iff_exists`, `Network.mem_scanFail_iff`): a
  trial succeeds when its seed is live and open and its cluster has mass at least `s`; it fails at a
  lower level when the cluster of the seed at that level has mass below `r`.
* **Scan bounds** (`Network.ScanBound`): a lower level loses, along every scan and for every
  selection of trials that is known when they start, at most a fraction `C₁` of the successes, plus
  an error `C₂` for each trial. The survival of an arm gives such a bound
  (`Network.ScanBound.of_survivalConst_le`).
* **The error is charged to the live open seeds** (`Network.ScanBound.sum_le`): a live seed is
  fresh, so it is open with the probability of the base level.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)
  {w : V → ℝ} {ν : E → ℝ}

/-! ### Scans of hyperedge seeds with one dead hyperedge -/

section Scan

variable {σs : ℕ → Finset V × Option E} {i : E}

/-- **A live seed** of a scan of hyperedges with `i` dead: it is not an earlier seed, and no earlier
open seed meets its cluster, `i` closed. -/
theorem seedLive_iff_forall_disjoint (hσ : ∀ k, (σs k).1 = ∅) (ω : E → Bool) {k : ℕ} {z : E}
    (hk : (σs k).2 = some z) (hz : z ≠ i) :
    SeedLive (σs k) (G.scanState σs {i} ω k) ↔ ∀ k' < k, (σs k').2 ≠ some z ∧
      ∀ z', (σs k').2 = some z' → z' ≠ i → ω z' = true →
        Disjoint (G.members z') (G.cluster (Function.update ω i false) (G.members z)) := by
  have hroots : ∀ k', Disjoint (G.exploreRoots (σs k').1 (σs k').2 (Function.update ω i false))
      (G.cluster (Function.update ω i false) (G.members z)) ↔
        ∀ z', (σs k').2 = some z' → z' ≠ i → ω z' = true →
          Disjoint (G.members z') (G.cluster (Function.update ω i false) (G.members z)) := by
    intro k'
    rw [hσ k']
    rcases (σs k').2 with _ | z'
    · simp
    · by_cases hi : z' = i
      · simp [exploreRoots, hi]
      · by_cases ho : ω z' = true <;> simp [exploreRoots, hi, ho]
  rw [G.seedLive_of_fst_eq_empty_iff hσ, piecewise_singleton, hk]
  simp only [Option.mem_def, Option.some.injEq, forall_eq', mem_singleton, hz, not_false_eq_true,
    true_and]
  rw [G.disjoint_cluster_comm, seedRoots_def, disjoint_biUnion_left]
  simp only [mem_range, ← forall₂_and]
  exact forall₂_congr fun k' _ => and_congr Iff.rfl (hroots k')

/-- The seed of a live trial is not the dead hyperedge. -/
theorem ne_of_seedLive (hσ : ∀ k, (σs k).1 = ∅) {ω : E → Bool} {k : ℕ} {z : E}
    (hk : (σs k).2 = some z) (hl : SeedLive (σs k) (G.scanState σs {i} ω k)) : z ≠ i := fun h =>
  ((G.seedLive_of_fst_eq_empty_iff hσ _ _ _).1 hl z hk).1 (mem_singleton.2 h)

variable {L : ℕ}

/-- The seed of the trial `k` of the scan run at the level index `b` is live and open. -/
def scanOpen (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b k : ℕ) :
    Set (E × Fin L → Bool) :=
  {ξ | SeedLive (σs k) (G.scanState σs D₀ (levelConfig b ξ) k) ∧
    ∃ z, (σs k).2 = some z ∧ levelConfig b ξ z = true}

/-- **Successes** of a scan of hyperedges with `i` dead: the seed is live and open, and its cluster
has mass at least `s > 0`, `i` closed. -/
theorem mem_scanSuccess_iff_exists (hσ : ∀ k, (σs k).1 = ∅) {s : ℝ} (hs : 0 < s) {b k : ℕ}
    {ξ : E × Fin L → Bool} :
    ξ ∈ G.scanSuccess w ν s ∅ σs {i} b k ↔ ξ ∈ G.scanOpen σs {i} b k ∧
      ∃ z, (σs k).2 = some z ∧
        s ≤ G.clusterMass w ν (Function.update (levelConfig b ξ) i false) (G.members z) := by
  simp only [scanSuccess, scanOpen, Set.mem_ofPred_eq, seedSucceeds_coe_empty, hσ k, and_assoc]
  refine and_congr_right fun hl => ?_
  rw [G.clusterMass_residual_eq hσ le_rfl hl, piecewise_singleton]
  generalize levelConfig b ξ = ω at hl ⊢
  rcases hz : (σs k).2 with _ | z
  · simp [hs]
  · have hzi := G.ne_of_seedLive hσ hz hl
    cases ho : ω z <;> simp [exploreRoots, Function.update_of_ne hzi, ho, hs]

/-- **Losses** of a scan of hyperedges with `i` dead: a live trial fails at the scale `r` at a lower
level when the cluster of its seed at that level, `i` closed, has mass below `r`. -/
theorem mem_scanFail_iff (hσ : ∀ k, (σs k).1 = ∅) {a b k : ℕ} (hab : a ≤ b)
    {ξ : E × Fin L → Bool} {z : E} (hz : (σs k).2 = some z)
    (hl : SeedLive (σs k) (G.scanState σs {i} (levelConfig b ξ) k)) (r : ℝ) :
    ξ ∈ G.scanFail w ν ∅ σs {i} b k a r ↔
      G.atomMass w ν (Function.update (levelConfig a ξ) i false) (.inr z) < r := by
  simp only [scanFail, Set.mem_ofPred_eq, seedFails_empty, hσ k]
  rw [G.clusterMass_residual_eq hσ (levelConfig_mono hab ξ) hl, piecewise_singleton, hz,
    G.atomMass_eq_clusterMass_exploreRoots]
  rfl

/-- Whether the seed of an earlier trial was live and open is known. -/
theorem scanOpen_congr {D₀ : Finset E} {b k : ℕ} {ξ ξ' : E × Fin L → Bool}
    (h : ∀ x ∈ G.scanRevealed σs D₀ b k ξ, ξ x = ξ' x) {j : ℕ} (hj : j < k) :
    ξ ∈ G.scanOpen σs D₀ b j ↔ ξ' ∈ G.scanOpen σs D₀ b j := by
  have hag : ∀ e ∈ (G.scanState σs D₀ (levelConfig b ξ) k).2,
      levelConfig b ξ e = levelConfig b ξ' e := fun e he =>
    levelConfig_congr fun m _ => h (e, m) (mem_product.2 ⟨he, mem_univ _⟩)
  simp only [scanOpen, Set.mem_ofPred_eq, G.scanState_eq_of_eqOn hag hj.le]
  refine and_congr_right fun hl => exists_congr fun z => and_congr_right fun hz => ?_
  have hzD : z ∈ (G.scanState σs D₀ (levelConfig b ξ) (j + 1)).2 := by
    rw [G.scanState_succ]
    simp [scanStep, hl, hz]
  rw [hag z (G.scanState_snd_mono σs D₀ _ hj hzD)]

open Classical in
/-- Whether fewer than `M` of the first `k` seeds were live and open is known after `k` trials. -/
theorem isScanHistory_count_scanOpen (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b k M : ℕ) :
    G.IsScanHistory (L := L) σs D₀ b k fun ξ =>
      if Nat.count (fun j => ξ ∈ G.scanOpen σs D₀ b j) k < M then 1 else 0 := by
  refine G.isScanHistory_of_eqOn fun ξ ξ' h => ?_
  have hc : Nat.count (fun j => ξ ∈ G.scanOpen σs D₀ b j) k =
      Nat.count (fun j => ξ' ∈ G.scanOpen σs D₀ b j) k := by
    simp only [Nat.count_eq_card_filter_range]
    exact congrArg card (filter_congr fun j hj => G.scanOpen_congr h (mem_range.1 hj))
  rw [hc]

end Scan

/-! ### Scan bounds -/

section Bound

variable {α : Type*} (L : ℕ)

/-- A **scan bound** at the hyperedge `i` with the constants `C₁`, `C₂`, for the base level `ℓ b`,
the lower levels `ℓ (a j)` and the scales `r j`, `j ∈ J`: along every scan of hyperedges with `i`
dead and for every selection `χ` of its trials that is known when they start, the successes that
fail at the lower levels number on average at most `C₁` times the successes plus `C₂` times the
trials. -/
def ScanBound (w : V → ℝ) (ν : E → ℝ) (s : ℝ) (i : E) (ℓ : ℕ → ℝ) (b : ℕ) (J : Finset α)
    (a : α → ℕ) (r : α → ℝ) (C₁ C₂ : ℝ) : Prop :=
  ∀ σs : ℕ → Finset V × Option E, (∀ k, (σs k).1 = ∅) →
    ∀ (n : ℕ) (χ : ℕ → (E × Fin L → Bool) → ℝ), (∀ k ξ, 0 ≤ χ k ξ) →
      (∀ k, G.IsScanHistory σs {i} b k (χ k)) →
        ∑ k ∈ range n, bernExp (levelBias ℓ L) (fun ξ =>
            (G.scanSuccess w ν s ∅ σs {i} b k).indicator 1 ξ *
              (∑ j ∈ J, (G.scanFail w ν ∅ σs {i} b k (a j) (r j)).indicator 1 ξ) * χ k ξ) ≤
          C₁ * ∑ k ∈ range n, bernExp (levelBias ℓ L) (fun ξ =>
              (G.scanSuccess w ν s ∅ σs {i} b k).indicator 1 ξ * χ k ξ) +
            C₂ * ∑ k ∈ range n, bernExp (levelBias ℓ L) (χ k)

variable {G L} {s : ℝ} {i : E} {ℓ : ℕ → ℝ} {b : ℕ} {J : Finset α} {a : α → ℕ} {r : α → ℝ}
  {C₁ C₂ : ℝ}

/-- **The survival of an arm as a scan bound** (`Network.sum_scan_le_selected`): the constants are
the constant of survival and the threshold `θ` with the prefix exceptions. -/
theorem ScanBound.of_survivalConst_le (hw : ∀ v, 0 ≤ w v) (hν : ∀ e, 1 ≤ ν e) {ℓ : ℕ → ℝ}
    (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (h1 : ∀ k, ℓ k < 1) {b : ℕ} (hb : b ≤ L) (hq : 0 < ℓ b)
    {K : ℝ} (hKq : (ℓ b)⁻¹ ≤ K) (hK1q : (1 - ℓ b)⁻¹ ≤ K) (J : Finset α) (a r : α → ℕ)
    (ha : ∀ j ∈ J, a j ≤ b) (haK : ∀ j ∈ J, K * (ℓ b - ℓ (a j)) ≤ 1 / 2) {s : ℝ}
    (hrs : ∀ j ∈ J, (r j : ℝ) ≤ s) (Lp : ℕ) {θ : ℝ} (hθ : 0 < θ) {C₁ C₂ : ℝ}
    (hC₁ : √(2 * K ^ 2 * Real.log θ⁻¹ *
        ∑ k ∈ range (Lp * J.sup r), probeWeight J r (fun j => ℓ b - ℓ (a j)) Lp k ^ 2) +
      K ^ 2 * Lp * ∑ j ∈ J, (r j : ℝ) * (ℓ b - ℓ (a j)) ^ 2 ≤ C₁)
    (hC₂ : #J * θ + ∑ j ∈ J, Real.exp (r j) *
      (1 - ℓ (a j) + ℓ (a j) / Real.exp 1) ^ (Lp * r j) ≤ C₂) (i : E) :
    G.ScanBound L w ν s i ℓ b J a (fun j => (r j : ℝ)) C₁ C₂ := fun σs _ n χ hχ hχh => by
  have hβ : IsBias (levelBias (ι := E) ℓ L) := isBias_levelBias hmono h1
  exact (G.sum_scan_le_selected hw σs {i} (fun e _ => hν e) s ∅ n h0 hmono h1 hb hq hKq hK1q J a r
    ha haK (fun j hj => WithTop.coe_le_coe.2 (hrs j hj)) Lp hθ χ (fun k _ => hχ k)
    fun k _ => hχh k).trans (add_le_add
      (mul_le_mul_of_nonneg_right hC₁ (sum_nonneg fun k _ => bernExp_nonneg hβ fun ξ =>
        mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (hχ k ξ)))
      (mul_le_mul_of_nonneg_right hC₂ (sum_nonneg fun k _ => bernExp_nonneg hβ (hχ k))))

/-- **The error of a scan is charged to its live open seeds**: a live seed is open with the
probability of the base level. -/
theorem ScanBound.sum_le (h : G.ScanBound L w ν s i ℓ b J a r C₁ C₂) (h0 : ℓ 0 = 0)
    (h1 : ∀ j, ℓ j ≠ 1) (hb : b ≤ L) (hq : ℓ b ≠ 0) {σs : ℕ → Finset V × Option E}
    (hσ : ∀ k, (σs k).1 = ∅) {n : ℕ} (hn : ∀ k < n, ∃ z, (σs k).2 = some z)
    {χ : ℕ → (E × Fin L → Bool) → ℝ} (hχ : ∀ k ξ, 0 ≤ χ k ξ)
    (hχh : ∀ k, G.IsScanHistory σs {i} b k (χ k)) :
    ∑ k ∈ range n, bernExp (levelBias ℓ L) (fun ξ =>
        (G.scanSuccess w ν s ∅ σs {i} b k).indicator 1 ξ *
          (∑ j ∈ J, (G.scanFail w ν ∅ σs {i} b k (a j) (r j)).indicator 1 ξ) * χ k ξ) ≤
      C₁ * ∑ k ∈ range n, bernExp (levelBias ℓ L) (fun ξ =>
          (G.scanSuccess w ν s ∅ σs {i} b k).indicator 1 ξ * χ k ξ) +
        C₂ / ℓ b * ∑ k ∈ range n, bernExp (levelBias ℓ L) (fun ξ =>
          (G.scanOpen σs {i} b k).indicator 1 ξ * χ k ξ) := by
  -- select the live trials
  let A : ℕ → Set (E × Fin L → Bool) := fun k =>
    {ξ | SeedLive (σs k) (G.scanState σs {i} (levelConfig b ξ) k)}
  have hA : ∀ k ξ, (G.scanSuccess w ν s ∅ σs {i} b k).indicator (1 : (E × Fin L → Bool) → ℝ) ξ *
      (A k).indicator 1 ξ = (G.scanSuccess w ν s ∅ σs {i} b k).indicator 1 ξ := fun k ξ => by
    by_cases hξ : ξ ∈ G.scanSuccess w ν s ∅ σs {i} b k
    · rw [Set.indicator_of_mem (show ξ ∈ A k from hξ.1), Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hξ, zero_mul]
  have key := h σs hσ n (fun k => (A k).indicator 1 * χ k)
    (fun k ξ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (hχ k ξ))
    fun k => (G.isScanHistory_indicator_seedLive σs {i} b k).mul (hχh k)
  have hopen : ∀ k ∈ range n, bernExp (levelBias ℓ L) ((A k).indicator 1 * χ k) =
      (ℓ b)⁻¹ * bernExp (levelBias ℓ L) (fun ξ =>
        (G.scanOpen σs {i} b k).indicator 1 ξ * χ k ξ) := fun k hk => by
    obtain ⟨z, hz⟩ := hn k (mem_range.1 hk)
    have e := G.bernExp_seedLive_mul_open h0 h1 hb σs {i} hz (hχh k)
    rw [eq_inv_mul_iff_mul_eq₀ hq]
    refine Eq.trans e.symm (bernExp_congr _ fun ξ => ?_)
    have hset : G.scanOpen (L := L) σs {i} b k = A k ∩ {ξ | levelConfig b ξ z = true} := by
      ext ξ
      simp only [scanOpen, hz, Option.some.injEq, exists_eq_left', A, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
    rw [hset, Set.inter_indicator_one, Pi.mul_apply]
    exact mul_right_comm _ _ _
  rw [sum_congr rfl hopen, ← mul_sum] at key
  refine (sum_le_sum fun k _ => le_of_eq ?_).trans (key.trans (add_le_add (le_of_eq ?_)
    (le_of_eq (by rw [div_eq_mul_inv, mul_assoc]))))
  · refine bernExp_congr _ fun ξ => ?_
    rw [Pi.mul_apply]
    conv_lhs => rw [← hA k ξ]
    ring
  · refine congrArg _ (sum_congr rfl fun k _ => bernExp_congr _ fun ξ => ?_)
    rw [Pi.mul_apply, ← mul_assoc, hA]

end Bound

end Percolation.Network
