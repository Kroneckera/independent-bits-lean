/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Levels
public import BernoulliCube.Trials
public import Percolation.Influence.Scan
public import Percolation.Influence.SurvivalScales
public import Percolation.Tools.Combinatorics.FirstSuccess

/-!
# Sequential trials

Outline: `GUIDE.md` §11.3. Catalog: `docs/04-four-point-covariance-and-influences.md`, Theorem 4.1;
sources: the thinned-arm influence bound, §2 (the freshness rule), §3 ("Survival with multiplicity")
and §6 (eq. (19)); the logarithmic gain for influences, §3 (eq. (6) and the reversed scans).

A scan (`Percolation.Influence.Scan`) runs through the seeds `σs 0, σs 1, …` from the dead
hyperedges `D₀`. On the coupling of the levels (`BernoulliCube.Levels`) it runs on the base level
`ℓ b`, and the bits of the revealed hyperedges form a stopping set (`Network.scanRevealed`). The
trial `k` succeeds (`Network.scanSuccess`) when its seed is live and passes the test at the base
level; its seed fails at the scale `r` at the level index `a` (`Network.scanFail`) in the residual
configuration of the trial. After `k` trials the state of the scan is known
(`Network.scanState_piecewise_scanRevealed`) and the bits not revealed are fresh, so the trial `k`
is a fresh trial in the residual network, and the survival of an arm applies to it, through the
theorem on sequential trials on a cube (`BernoulliCube.sum_bernExp_trials_le`):

* `Network.sum_scan_le_selected`: for selectors `χ k ≥ 0` known after `k` trials
  (`Network.IsScanHistory`), `∑_k E[1(success_k) (∑_j 1(fail_{k,j})) χ_k] ≤
  c_θ ∑_k E[1(success_k) χ_k] + ε_θ ∑_k E χ_k`, with the constant `c_θ` of
  `Network.sum_survivalLoss_le_of_le` and the error
  `ε_θ = #J θ + ∑_j e ^ {r_j} (1 - u_j + u_j / e) ^ {L r_j}`.
* `Network.sum_scan_first_le`: the variant with a preliminary exposure: trial `0` exposes a
  cluster, the scan continues only on an event decided by that exposure, and the loss is counted
  at the first later success.
* `Network.sum_indicator_scanSuccess_first` and `Network.sum_indicator_scanSuccess_after_first`:
  a scan has at most one first success, and `(N - 1)₊` successes after the first among `N`.
-/

@[expose] public section

open BernoulliCube Finset

/-! ### Scans of a network -/

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Network V E)

variable {L : ℕ}

/-- The bits revealed by the first `k` trials of the scan run at the level index `b`: all the bits
of the revealed hyperedges. -/
noncomputable def scanRevealed (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b k : ℕ)
    (ξ : E × Fin L → Bool) : Finset (E × Fin L) :=
  (G.scanState σs D₀ (levelConfig b ξ) k).2 ×ˢ univ

/-- **The revealed bits form a stopping set**: two bit vectors that agree on the bits revealed in
one of them reveal the same bits, and the scans agree up to the trial `k`. -/
theorem isStoppingSet_scanRevealed (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b k : ℕ) :
    IsStoppingSet (G.scanRevealed (L := L) σs D₀ b k) := by
  intro x y hxy
  have hD : ∀ e ∈ (G.scanState σs D₀ (levelConfig b x) k).2,
      levelConfig b x e = levelConfig b y e := fun e he =>
    levelConfig_congr fun j _ =>
      hxy (e, j) (Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩)
  have hst := G.scanState_eq_of_eqOn (ω := levelConfig b x) (ω' := levelConfig b y) hD
    (le_refl k)
  unfold scanRevealed
  rw [hst]

/-- The states of the scan up to the trial `k` are known after `k` trials. -/
theorem scanState_piecewise_scanRevealed (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b : ℕ)
    {j k : ℕ} (hjk : j ≤ k) (ξ ξ' : E × Fin L → Bool) :
    G.scanState σs D₀ (levelConfig b ((G.scanRevealed σs D₀ b k ξ).piecewise ξ ξ')) j =
      G.scanState σs D₀ (levelConfig b ξ) j := by
  refine G.scanState_eq_of_eqOn (ω := levelConfig b ξ) (fun e he => levelConfig_congr
    fun j _ => ?_) hjk
  have hmem : (e, j) ∈ G.scanRevealed σs D₀ b k ξ :=
    Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩
  exact (Finset.piecewise_eq_of_mem _ _ _ hmem).symm

/-- A function of the bits is known after the first `k` trials of the scan run at the level index
`b`: it does not change when the unrevealed bits are resampled. -/
def IsScanHistory (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b k : ℕ)
    (χ : (E × Fin L → Bool) → ℝ) : Prop :=
  ∀ ξ ξ', χ ((G.scanRevealed σs D₀ b k ξ).piecewise ξ ξ') = χ ξ

/-- A function known from the revealed bits is known after `k` trials. -/
theorem isScanHistory_of_eqOn {σs : ℕ → Finset V × Option E} {D₀ : Finset E} {b k : ℕ}
    {χ : (E × Fin L → Bool) → ℝ}
    (h : ∀ ξ ξ', (∀ e ∈ G.scanRevealed σs D₀ b k ξ, ξ e = ξ' e) → χ ξ = χ ξ') :
    G.IsScanHistory σs D₀ b k χ := fun ξ _ =>
  (h ξ _ fun _ hx => (Finset.piecewise_eq_of_mem _ _ _ hx).symm).symm

variable {G} in
/-- Products of known functions are known. -/
theorem IsScanHistory.mul {σs : ℕ → Finset V × Option E} {D₀ : Finset E} {b k : ℕ}
    {χ χ' : (E × Fin L → Bool) → ℝ} (h : G.IsScanHistory σs D₀ b k χ)
    (h' : G.IsScanHistory σs D₀ b k χ') : G.IsScanHistory σs D₀ b k (χ * χ') :=
  fun ξ ξ' => by simp only [Pi.mul_apply, h ξ ξ', h' ξ ξ']

/-- A known function agrees on two bit vectors that agree on the bits revealed after `k` trials. -/
private theorem eq_of_isScanHistory {σs : ℕ → Finset V × Option E} {D₀ : Finset E}
    {b k : ℕ} {χ : (E × Fin L → Bool) → ℝ} (h : G.IsScanHistory σs D₀ b k χ)
    {ξ ξ' : E × Fin L → Bool}
    (hξ : ∀ x ∈ G.scanRevealed σs D₀ b k ξ, ξ x = ξ' x) : χ ξ = χ ξ' := by
  rw [← h ξ ξ', Finset.piecewise_congr _ hξ fun _ _ => rfl, Finset.piecewise_same]

/-- The bits revealed after `k` trials are revealed after every later number of trials. -/
private theorem scanRevealed_mono (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (ξ : E × Fin L → Bool) :
    G.scanRevealed σs D₀ b k ξ ⊆ G.scanRevealed σs D₀ b k' ξ :=
  Finset.product_subset_product_left (G.scanState_snd_mono σs D₀ (levelConfig b ξ) hk)

variable {G} in
/-- What is known after `k` trials is known later. -/
theorem IsScanHistory.mono {σs : ℕ → Finset V × Option E} {D₀ : Finset E} {b k k' : ℕ}
    {χ : (E × Fin L → Bool) → ℝ} (h : G.IsScanHistory σs D₀ b k χ) (hk : k ≤ k') :
    G.IsScanHistory σs D₀ b k' χ :=
  G.isScanHistory_of_eqOn fun _ _ hξ =>
    G.eq_of_isScanHistory h fun x hx => hξ x (G.scanRevealed_mono σs D₀ b hk _ hx)

/-- The trial `k` of the scan run at the level index `b` passes the test `(S, ρ)`: its seed is
live and passes the test in the residual configuration at the level index `b`. -/
def scanSuccess (w : V → ℝ) (ν : E → ℝ) (S : WithTop ℝ) (ρ : Finset V)
    (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b k : ℕ) : Set (E × Fin L → Bool) :=
  {ξ | SeedLive (σs k) (G.scanState σs D₀ (levelConfig b ξ) k) ∧
    G.SeedSucceeds w ν S ρ (σs k).1 (σs k).2
      ((G.scanState σs D₀ (levelConfig b ξ) k).2.piecewise ⊥ (levelConfig b ξ))}

/-- The seed of the trial `k` of the scan run at the level index `b` fails at the scale `r` at
the level index `a`, in the residual configuration of the trial. -/
def scanFail (w : V → ℝ) (ν : E → ℝ) (ρ : Finset V) (σs : ℕ → Finset V × Option E) (D₀ : Finset E)
    (b k a : ℕ) (r : ℝ) : Set (E × Fin L → Bool) :=
  {ξ | G.SeedFails w ν ρ (σs k).1 (σs k).2 r
    ((G.scanState σs D₀ (levelConfig b ξ) k).2.piecewise ⊥ (levelConfig a ξ))}

/-- Two bit vectors that agree on the bits revealed after `k` trials agree on the outcome of every
earlier trial `j < k`. -/
private theorem mem_scanSuccess_iff (w : V → ℝ) (ν : E → ℝ) (S : WithTop ℝ) (ρ : Finset V)
    (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b : ℕ) {j k : ℕ} (hjk : j < k)
    {ξ ξ' : E × Fin L → Bool} (hξ : ∀ x ∈ G.scanRevealed σs D₀ b k ξ, ξ x = ξ' x) :
    ξ ∈ G.scanSuccess w ν S ρ σs D₀ b j ↔ ξ' ∈ G.scanSuccess w ν S ρ σs D₀ b j := by
  have hcfg : ∀ e ∈ (G.scanState σs D₀ (levelConfig b ξ) k).2,
      levelConfig b ξ e = levelConfig b ξ' e := fun e he =>
    levelConfig_congr fun j' _ => hξ (e, j') (Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩)
  have hst := scanState_eq_of_eqOn hcfg hjk.le
  simp only [scanSuccess, Set.mem_ofPred_eq]
  rw [hst]
  refine and_congr_right fun hlive => ?_
  obtain ⟨-, hC, hO⟩ := trial_congr hlive fun e he =>
    hcfg e (G.scanState_snd_mono σs D₀ (levelConfig b ξ) (Nat.succ_le_of_lt hjk) he)
  rw [trialCluster_def, trialCluster_def] at hC
  simp only [SeedSucceeds, clusterMass_def, hC, hO]

/-- A set whose membership is known after `k` trials has an indicator known after `k` trials. -/
private theorem isScanHistory_indicator_of_iff (σs : ℕ → Finset V × Option E)
    (D₀ : Finset E) (b k : ℕ) {S : Set (E × Fin L → Bool)}
    (h : ∀ ξ ξ', (∀ x ∈ G.scanRevealed σs D₀ b k ξ, ξ x = ξ' x) →
      (ξ ∈ S ↔ ξ' ∈ S)) :
    G.IsScanHistory σs D₀ b k (S.indicator 1) :=
  G.isScanHistory_of_eqOn fun ξ ξ' hξ => Set.indicator_eq_indicator (h ξ ξ' hξ) rfl

/-- Some trial `j` with `k₀ ≤ j < k` of the scan passed the test. -/
def scanSuccessBefore (w : V → ℝ) (ν : E → ℝ) (S : WithTop ℝ) (ρ : Finset V)
    (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b k₀ k : ℕ) : Set (E × Fin L → Bool) :=
  {ξ | ∃ j ∈ Ico k₀ k, ξ ∈ G.scanSuccess w ν S ρ σs D₀ b j}

/-- Whether an earlier trial passed is known: the membership in `scanSuccessBefore` is invariant
under the changes of the bits that the trial `k` does not reveal. -/
private theorem mem_scanSuccessBefore_iff (w : V → ℝ) (ν : E → ℝ) (S : WithTop ℝ)
    (ρ : Finset V)
    (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b k₀ k : ℕ)
    {ξ ξ' : E × Fin L → Bool} (hξ : ∀ x ∈ G.scanRevealed σs D₀ b k ξ, ξ x = ξ' x) :
    ξ ∈ G.scanSuccessBefore w ν S ρ σs D₀ b k₀ k ↔
      ξ' ∈ G.scanSuccessBefore w ν S ρ σs D₀ b k₀ k := by
  unfold scanSuccessBefore
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun j => and_congr_right fun hj =>
    G.mem_scanSuccess_iff w ν S ρ σs D₀ b (Finset.mem_Ico.1 hj).2 hξ

/-- Whether an earlier trial passed is known. -/
theorem isScanHistory_indicator_scanSuccessBefore (w : V → ℝ) (ν : E → ℝ) (S : WithTop ℝ)
    (ρ : Finset V) (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b k₀ k : ℕ) :
    G.IsScanHistory σs D₀ b k
      ((G.scanSuccessBefore (L := L) w ν S ρ σs D₀ b k₀ k).indicator 1) :=
  G.isScanHistory_indicator_of_iff σs D₀ b k fun _ _ hξ =>
    G.mem_scanSuccessBefore_iff w ν S ρ σs D₀ b k₀ k hξ

/-- Whether no earlier trial passed is known. -/
theorem isScanHistory_indicator_compl_scanSuccessBefore (w : V → ℝ) (ν : E → ℝ)
    (S : WithTop ℝ) (ρ : Finset V) (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b k₀ k : ℕ) :
    G.IsScanHistory σs D₀ b k
      ((G.scanSuccessBefore (L := L) w ν S ρ σs D₀ b k₀ k)ᶜ.indicator 1) :=
  G.isScanHistory_indicator_of_iff σs D₀ b k fun _ _ hξ =>
    (G.mem_scanSuccessBefore_iff w ν S ρ σs D₀ b k₀ k hξ).not

/-- **The first success of a scan**: on every bit vector, among the trials `k₀ ≤ k < n` at most
one passes with no earlier success from `k₀` on, and one does when some trial passes. -/
theorem sum_indicator_scanSuccess_first (w : V → ℝ) (ν : E → ℝ) (S : WithTop ℝ) (ρ : Finset V)
    (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b k₀ n : ℕ) (ξ : E × Fin L → Bool) :
    ∑ k ∈ Ico k₀ n, (G.scanSuccess w ν S ρ σs D₀ b k).indicator 1 ξ *
        (G.scanSuccessBefore w ν S ρ σs D₀ b k₀ k)ᶜ.indicator 1 ξ =
      (G.scanSuccessBefore w ν S ρ σs D₀ b k₀ n).indicator (1 : (E × Fin L → Bool) → ℝ) ξ := by
  classical
  have h := Finset.sum_ite_first (fun k => ξ ∈ G.scanSuccess w ν S ρ σs D₀ b k) k₀ n
  simpa only [scanSuccessBefore, Set.indicator_apply, Pi.one_apply, Set.mem_compl_iff,
    Set.mem_ofPred_eq, ite_mul, one_mul, zero_mul, ← ite_and, not_exists, not_and] using h

open Classical in
/-- **The successes after the first**: on every bit vector, `(N - 1)₊` of the trials
`k₀ ≤ k < n` pass after an earlier success from `k₀` on, where `N` of them pass. -/
theorem sum_indicator_scanSuccess_after_first (w : V → ℝ) (ν : E → ℝ) (S : WithTop ℝ)
    (ρ : Finset V) (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (b k₀ n : ℕ)
    (ξ : E × Fin L → Bool) :
    ∑ k ∈ Ico k₀ n, (G.scanSuccess w ν S ρ σs D₀ b k).indicator 1 ξ *
        (G.scanSuccessBefore w ν S ρ σs D₀ b k₀ k).indicator 1 ξ =
      ((#{k ∈ Ico k₀ n | ξ ∈ G.scanSuccess w ν S ρ σs D₀ b k} - 1 : ℕ) : ℝ) := by
  have h := Finset.sum_ite_after_first (fun k => ξ ∈ G.scanSuccess w ν S ρ σs D₀ b k) k₀ n
  simpa only [scanSuccessBefore, Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, ite_mul,
    one_mul, zero_mul, ← ite_and] using h

/-- Resampling the bits that are not revealed resamples the residual configurations. -/
private theorem piecewise_levelConfig_piecewise (σs : ℕ → Finset V × Option E) (D₀ : Finset E)
    (b k c : ℕ) (ξ ξ' : E × Fin L → Bool) :
    (G.scanState σs D₀ (levelConfig b ξ) k).2.piecewise ⊥
        (levelConfig c ((G.scanRevealed σs D₀ b k ξ).piecewise ξ ξ')) =
      (G.scanState σs D₀ (levelConfig b ξ) k).2.piecewise ⊥ (levelConfig c ξ') :=
  Finset.piecewise_congr _ (fun _ _ => rfl) fun e he => levelConfig_congr fun j _ =>
    Finset.piecewise_eq_of_notMem _ _ _ (by simp [scanRevealed, he])

/-- **Sequential trials in a network**, the error charged per selected trial (thinned-arm source,
§2 freshness rule and §3; logarithmic gain, §3). Scan the seeds `σs` from the dead hyperedges
`D₀` at the base level `q = ℓ b` of the coupling of the levels, and let the selectors `χ k ≥ 0`
be known after `k` trials. Given its history, each trial is a fresh trial in the residual
network, so the survival of an arm (`Network.sum_survivalLoss_le_of_le`) applies to it when its
probability of success is at least `θ`, and the trials below `θ` cost at most `θ` per scale and
per unit of selector. -/
theorem sum_scan_le_selected {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v)
    (σs : ℕ → Finset V × Option E) (D₀ : Finset E) (hν : ∀ e ∉ D₀, 1 ≤ ν e) (S : WithTop ℝ)
    (ρ : Finset V) (n : ℕ)
    {ℓ : ℕ → ℝ} (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (h1 : ∀ k, ℓ k < 1) {b : ℕ} (hb : b ≤ L)
    (hq : 0 < ℓ b) {K : ℝ} (hKq : (ℓ b)⁻¹ ≤ K) (hK1q : (1 - ℓ b)⁻¹ ≤ K) {α : Type*}
    (J : Finset α) (a r : α → ℕ) (ha : ∀ j ∈ J, a j ≤ b)
    (haK : ∀ j ∈ J, K * (ℓ b - ℓ (a j)) ≤ 1 / 2) (hrS : ∀ j ∈ J, ((r j : ℝ) : WithTop ℝ) ≤ S)
    (Lp : ℕ) {θ : ℝ} (hθ : 0 < θ) (χ : ℕ → (E × Fin L → Bool) → ℝ)
    (hχ : ∀ k < n, ∀ ξ, 0 ≤ χ k ξ) (hχh : ∀ k < n, G.IsScanHistory σs D₀ b k (χ k)) :
    ∑ k ∈ range n, bernExp (levelBias ℓ L) (fun ξ =>
        (G.scanSuccess w ν S ρ σs D₀ b k).indicator 1 ξ *
          (∑ j ∈ J, (G.scanFail w ν ρ σs D₀ b k (a j) (r j)).indicator 1 ξ) * χ k ξ) ≤
      (Real.sqrt (2 * K ^ 2 * Real.log θ⁻¹ *
          ∑ k ∈ range (Lp * J.sup r), probeWeight J r (fun j => ℓ b - ℓ (a j)) Lp k ^ 2) +
        K ^ 2 * Lp * ∑ j ∈ J, (r j : ℝ) * (ℓ b - ℓ (a j)) ^ 2) *
          ∑ k ∈ range n, bernExp (levelBias ℓ L) (fun ξ =>
            (G.scanSuccess w ν S ρ σs D₀ b k).indicator 1 ξ * χ k ξ) +
        (#J * θ +
          ∑ j ∈ J, Real.exp (r j) * (1 - ℓ (a j) + ℓ (a j) / Real.exp 1) ^ (Lp * r j)) *
            ∑ k ∈ range n, bernExp (levelBias ℓ L) (χ k) := by
  have hβ : IsBias (levelBias (ι := E) ℓ L) := isBias_levelBias hmono h1
  have h1' : ∀ j, ℓ j ≠ 1 := fun j => (h1 j).ne
  have hℓ0 : ∀ j, 0 ≤ ℓ j := fun j => h0 ▸ hmono (Nat.zero_le j)
  refine sum_bernExp_trials_le hβ n (G.scanRevealed σs D₀ b)
    (fun k _ => G.isStoppingSet_scanRevealed σs D₀ b k) (G.scanSuccess w ν S ρ σs D₀ b)
    (fun k ξ => ∑ j ∈ J, (G.scanFail w ν ρ σs D₀ b k (a j) (r j)).indicator 1 ξ) χ
    (by positivity) (sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg
      (add_nonneg (sub_nonneg.2 (h1 _).le) (div_nonneg (hℓ0 _) (Real.exp_pos 1).le)) _)) hθ.le
    (fun k _ ξ => ⟨sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _,
      (sum_le_sum fun j _ => Set.indicator_le_self' (fun _ _ => zero_le_one) ξ).trans_eq
        (by simp)⟩) hχ hχh fun k _ ξ hθw => ?_
  set st := G.scanState σs D₀ (levelConfig b ξ) k
  -- the outcome of the trial after resampling the bits that are not revealed
  have hst : ∀ ξ', G.scanState σs D₀ (levelConfig b ((G.scanRevealed σs D₀ b k ξ).piecewise ξ ξ'))
      k = st := G.scanState_piecewise_scanRevealed σs D₀ b le_rfl ξ
  have hsucc : ∀ ξ', (G.scanRevealed σs D₀ b k ξ).piecewise ξ ξ' ∈
      G.scanSuccess w ν S ρ σs D₀ b k ↔ SeedLive (σs k) st ∧
        G.SeedSucceeds w ν S ρ (σs k).1 (σs k).2 (st.2.piecewise ⊥ (levelConfig b ξ')) :=
    fun ξ' => by
    rw [scanSuccess, Set.mem_ofPred_eq, hst, G.piecewise_levelConfig_piecewise]
  have hfail : ∀ j ξ', (G.scanRevealed σs D₀ b k ξ).piecewise ξ ξ' ∈
      G.scanFail w ν ρ σs D₀ b k (a j) (r j) ↔
        G.SeedFails w ν ρ (σs k).1 (σs k).2 (r j) (st.2.piecewise ⊥ (levelConfig (a j) ξ')) :=
    fun j ξ' => by
      rw [scanFail, Set.mem_ofPred_eq, hst, G.piecewise_levelConfig_piecewise]
  by_cases hl : SeedLive (σs k) st
  · have hP : condOn (levelBias ℓ L) (G.scanRevealed σs D₀ b k ξ)
        ((G.scanSuccess w ν S ρ σs D₀ b k).indicator 1) ξ =
          G.successProb w ν S ρ (σs k).1 (σs k).2 st.2 (ℓ b) := by
      rw [successProb, bernProb_def, ← bernExp_levelConfig h0 h1' hb]
      exact bernExp_congr _ fun ξ' =>
        Set.indicator_eq_indicator ((hsucc ξ').trans (and_iff_right hl)) rfl
    have hL : condOn (levelBias ℓ L) (G.scanRevealed σs D₀ b k ξ)
        (fun y => (G.scanSuccess w ν S ρ σs D₀ b k).indicator 1 y *
          ∑ j ∈ J, (G.scanFail w ν ρ σs D₀ b k (a j) (r j)).indicator 1 y) ξ =
        ∑ j ∈ J, G.survivalLoss w ν S ρ (σs k).1 (σs k).2 st.2 (ℓ b) (ℓ (a j)) (r j) := by
      simp only [condOn_apply, mul_sum]
      rw [bernExp_finset_sum]
      refine sum_congr rfl fun j hj => ?_
      refine Eq.trans (bernExp_congr _ fun ξ' => ?_)
        (bernExp_levelConfig_two h0 h1' (ha j hj) hb fun x ω =>
          {ω | G.SeedSucceeds w ν S ρ (σs k).1 (σs k).2 ω}.indicator (1 : (E → Bool) → ℝ)
            (st.2.piecewise ⊥ ω) *
          {ω | G.SeedFails w ν ρ (σs k).1 (σs k).2 (r j) ω}.indicator (1 : (E → Bool) → ℝ)
            (st.2.piecewise ⊥ x))
      exact congrArg₂ (· * ·)
        (Set.indicator_eq_indicator ((hsucc ξ').trans (and_iff_right hl)) rfl)
        (Set.indicator_eq_indicator (hfail j ξ') rfl)
    rw [hL, hP]
    exact G.sum_survivalLoss_le_of_le hw
      (fun e he => hν e fun h => he (G.subset_scanState_snd σs D₀ (levelConfig b ξ) k h)) S ρ
      (σs k).1 (σs k).2 hq (h1 b) hKq hK1q J r (fun j => ℓ (a j)) (fun j hj => hmono (ha j hj))
      haK hrS Lp hθ (hP ▸ hθw)
  · -- a seed that is not live never passes
    refine absurd (hθw.trans_eq ((bernExp_congr _ fun ξ' => ?_).trans (bernExp_const _ 0)))
      hθ.not_ge
    exact Set.indicator_of_notMem (fun h => hl ((hsucc ξ').1 h).1) _

/-- **The first success after a preliminary exposure** (thinned-arm source, first term of (11)
and (19); logarithmic gain, the reversed scans of §3). The trial `0` exposes the cluster of
`σs 0`; on an event `P` decided by that exposure the scan goes on, and the loss is counted at the
first later success. Its expectation is at most `c_θ P(P, some later success)` plus the
exceptions. -/
theorem sum_scan_first_le {w : V → ℝ} {ν : E → ℝ} (hw : ∀ v, 0 ≤ w v) (σs : ℕ → Finset V × Option E)
    (D₀ : Finset E) (hν : ∀ e ∉ D₀, 1 ≤ ν e) (S : WithTop ℝ) (ρ : Finset V) (n : ℕ)
    {ℓ : ℕ → ℝ} (h0 : ℓ 0 = 0) (hmono : Monotone ℓ) (h1 : ∀ k, ℓ k < 1) {b : ℕ} (hb : b ≤ L)
    (hq : 0 < ℓ b) {K : ℝ} (hKq : (ℓ b)⁻¹ ≤ K) (hK1q : (1 - ℓ b)⁻¹ ≤ K) {α : Type*}
    (J : Finset α) (a r : α → ℕ) (ha : ∀ j ∈ J, a j ≤ b)
    (haK : ∀ j ∈ J, K * (ℓ b - ℓ (a j)) ≤ 1 / 2) (hrS : ∀ j ∈ J, ((r j : ℝ) : WithTop ℝ) ≤ S)
    (Lp : ℕ) {θ : ℝ} (hθ : 0 < θ) (P : Set (E × Fin L → Bool))
    (hP : G.IsScanHistory σs D₀ b 1 (P.indicator 1)) :
    bernExp (levelBias ℓ L) (fun ξ => P.indicator 1 ξ *
        ∑ k ∈ Ico 1 n, (G.scanSuccess w ν S ρ σs D₀ b k).indicator 1 ξ *
          (G.scanSuccessBefore w ν S ρ σs D₀ b 1 k)ᶜ.indicator 1 ξ *
            ∑ j ∈ J, (G.scanFail w ν ρ σs D₀ b k (a j) (r j)).indicator 1 ξ) ≤
      (Real.sqrt (2 * K ^ 2 * Real.log θ⁻¹ *
          ∑ k ∈ range (Lp * J.sup r), probeWeight J r (fun j => ℓ b - ℓ (a j)) Lp k ^ 2) +
        K ^ 2 * Lp * ∑ j ∈ J, (r j : ℝ) * (ℓ b - ℓ (a j)) ^ 2) *
          bernExp (levelBias ℓ L) (fun ξ => P.indicator 1 ξ *
            (G.scanSuccessBefore w ν S ρ σs D₀ b 1 n).indicator 1 ξ) +
        n * (#J * θ +
          ∑ j ∈ J, Real.exp (r j) * (1 - ℓ (a j) + ℓ (a j) / Real.exp 1) ^ (Lp * r j)) := by
  have hβ : IsBias (levelBias (ι := E) ℓ L) := isBias_levelBias hmono h1
  -- the selector: the exposure lies in `P`, and no trial from the first on has passed before
  set χ : ℕ → (E × Fin L → Bool) → ℝ := fun k => if k = 0 then 0 else
    P.indicator 1 * (G.scanSuccessBefore w ν S ρ σs D₀ b 1 k)ᶜ.indicator 1 with hχ
  have hχ0 : ∀ k ≠ 0, χ k =
      P.indicator 1 * (G.scanSuccessBefore w ν S ρ σs D₀ b 1 k)ᶜ.indicator 1 :=
    fun k hk => ite_eq_right hk
  have hind : ∀ (B : Set (E × Fin L → Bool)) ξ, 0 ≤ B.indicator (1 : (E × Fin L → Bool) → ℝ) ξ ∧
      B.indicator (1 : (E × Fin L → Bool) → ℝ) ξ ≤ 1 := fun B ξ =>
    ⟨Set.indicator_nonneg (fun _ _ => zero_le_one) ξ,
      Set.indicator_le_self' (fun _ _ => zero_le_one) ξ⟩
  have hχ01 : ∀ k ξ, 0 ≤ χ k ξ ∧ χ k ξ ≤ 1 := fun k ξ => by
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨le_rfl, zero_le_one⟩
    · rw [hχ0 k hk, Pi.mul_apply]
      exact ⟨mul_nonneg (hind _ ξ).1 (hind _ ξ).1,
        (mul_le_of_le_one_left (hind _ ξ).1 (hind _ ξ).2).trans (hind _ ξ).2⟩
  have hχh : ∀ k < n, G.IsScanHistory σs D₀ b k (χ k) := fun k _ => by
    rcases eq_or_ne k 0 with rfl | hk
    · exact fun _ _ => rfl
    · rw [hχ0 k hk]
      exact (hP.mono (Nat.one_le_iff_ne_zero.2 hk)).mul
        (G.isScanHistory_indicator_compl_scanSuccessBefore w ν S ρ σs D₀ b 1 k)
  -- the trial `0` has no weight
  have hsum : ∀ g : ℕ → (E × Fin L → Bool) → ℝ,
      ∑ k ∈ range n, bernExp (levelBias ℓ L) (fun ξ => g k ξ * χ k ξ) =
        bernExp (levelBias ℓ L) (fun ξ => P.indicator 1 ξ * ∑ k ∈ Ico 1 n,
          g k ξ * (G.scanSuccessBefore w ν S ρ σs D₀ b 1 k)ᶜ.indicator 1 ξ) := fun g => by
    rw [← bernExp_finset_sum]
    refine bernExp_congr _ fun ξ => ?_
    rw [mul_sum]
    refine (sum_subset (fun k hk => mem_range.2 (mem_Ico.1 hk).2) fun k hk hk' => ?_).symm.trans
      (sum_congr rfl fun k hk => ?_)
    · obtain rfl : k = 0 := by
        by_contra h
        exact hk' (mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 h, mem_range.1 hk⟩)
      exact mul_zero _
    · rw [hχ0 k (Nat.one_le_iff_ne_zero.1 (mem_Ico.1 hk).1), Pi.mul_apply, mul_left_comm]
  have key := G.sum_scan_le_selected hw σs D₀ hν S ρ n h0 hmono h1 hb hq hKq hK1q J a r ha haK
    hrS Lp hθ χ (fun k _ ξ => (hχ01 k ξ).1) hχh
  rw [hsum, hsum] at key
  simp only [G.sum_indicator_scanSuccess_first, mul_right_comm _ (∑ j ∈ J, _) _] at key
  refine key.trans (add_le_add le_rfl ?_)
  rw [mul_comm (n : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_
    (add_nonneg (by positivity) (sum_nonneg fun j _ => mul_nonneg (Real.exp_pos _).le (pow_nonneg
      (add_nonneg (sub_nonneg.2 (h1 _).le) (div_nonneg (h0 ▸ hmono (Nat.zero_le _))
        (Real.exp_pos 1).le)) _)))
  calc ∑ k ∈ range n, bernExp (levelBias ℓ L) (χ k)
      ≤ ∑ _k ∈ range n, (1 : ℝ) := sum_le_sum fun k _ =>
        (bernExp_mono hβ fun ξ => (hχ01 k ξ).2).trans_eq (bernExp_const _ 1)
    _ = n := by simp

/-- Whether the seed of the trial `k` is live is known after `k` trials. -/
theorem isScanHistory_indicator_seedLive (σs : ℕ → Finset V × Option E) (D₀ : Finset E)
    (b k : ℕ) :
    G.IsScanHistory (L := L) σs D₀ b k
      ({ξ | SeedLive (σs k) (G.scanState σs D₀ (levelConfig b ξ) k)}.indicator 1) := by
  intro ξ ξ'
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
    G.scanState_piecewise_scanRevealed σs D₀ b le_rfl ξ ξ']

/-- **A live seed hyperedge is fresh** (logarithmic gain, §3: a live trial opens its seed with
the probability of the base level). For a selector `χ` known after `k` trials and a seed
hyperedge `z` of the trial `k`, `E[1(live) χ 1(z open)] = ℓ b E[1(live) χ]`. -/
theorem bernExp_seedLive_mul_open {ℓ : ℕ → ℝ} (h0 : ℓ 0 = 0) (h1 : ∀ j, ℓ j ≠ 1) {b : ℕ}
    (hb : b ≤ L) (σs : ℕ → Finset V × Option E) (D₀ : Finset E) {k : ℕ} {z : E}
    (hz : (σs k).2 = some z) {χ : (E × Fin L → Bool) → ℝ} (hχ : G.IsScanHistory σs D₀ b k χ) :
    bernExp (levelBias ℓ L) (fun ξ =>
        {ξ | SeedLive (σs k) (G.scanState σs D₀ (levelConfig b ξ) k)}.indicator 1 ξ * χ ξ *
          {ξ : E × Fin L → Bool | levelConfig b ξ z = true}.indicator 1 ξ) =
      ℓ b * bernExp (levelBias ℓ L) (fun ξ =>
        {ξ | SeedLive (σs k) (G.scanState σs D₀ (levelConfig b ξ) k)}.indicator 1 ξ * χ ξ) := by
  have hopen : bernExp (levelBias ℓ L)
      ({ξ : E × Fin L → Bool | levelConfig b ξ z = true}.indicator 1) = ℓ b := by
    rw [← bernExp_bit (fun _ : E => ℓ b) z, ← bernExp_levelConfig h0 h1 hb]
    exact bernExp_congr _ fun ξ => by simp [Set.indicator_apply, bitInd]
  rw [← bernExp_const_mul]
  refine (bernExp_congr _ fun ξ => mul_comm _ _).trans
    (((G.isStoppingSet_scanRevealed σs D₀ b k).bernExp_mul _ _
      ((G.isScanHistory_indicator_seedLive σs D₀ b k).mul hχ)).trans (bernExp_congr _ fun ξ => ?_))
  by_cases hl : SeedLive (σs k) (G.scanState σs D₀ (levelConfig b ξ) k)
  · -- the bits of a live seed are not revealed
    congr 1
    rw [← hopen, condOn_apply]
    refine bernExp_congr _ fun ξ' => Set.indicator_eq_indicator ?_ rfl
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, levelConfig_congr fun m _ =>
      Finset.piecewise_eq_of_notMem _ _ _ (by simp [scanRevealed, hl.2 z hz])]
  · simp [Set.indicator_of_notMem (show ξ ∉ {ξ | SeedLive (σs k)
      (G.scanState σs D₀ (levelConfig b ξ) k)} from hl)]

end Percolation.Network
