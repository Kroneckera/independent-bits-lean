/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import PosetLaws.Tools.Combinatorics.FinThree
public import Mathlib.Tactic.LinearCombination
public import Percolation.Law.Probability.Defs

/-!
# Three-terminal laws: definitions

Outline: `GUIDE.md` §7.9.

* The partitions of three terminals are `⊥`, `alone 0`, `alone 1`, `alone 2`, `⊤`
  (`setoid_fin_three_cases`, `sum_setoid_fin_three`). For three distinct terminals `i`, `j`, `k`
  each of them is described by two or three relations (`setoid_fin_three_eq_top_iff`,
  `setoid_fin_three_eq_bot_iff`, `setoid_fin_three_eq_alone_iff`), and the block of `{i, j}` is
  `alone k` (`block_pair_fin_three`).
* `rootCov μ i j k` is the covariance of the events `i ∼ j` and `i ∼ k` under a law `μ` on three
  terminals. For the law of a network it is the covariance of the two connection events
  (`rootCov_termLaw`), and the masses are the probabilities of the corresponding events
  (`termLaw_fin_three_top`, `termLaw_fin_three_bot`, `termLaw_alone`).
* A law on three terminals is determined by its total mass, the mass of `⊥` and the isolation
  probabilities (`eq_of_isolProb`), or by its total mass, the mass of `⊤` and the connection
  probabilities (`eq_of_connProb`).
* `cubicRegion` is the set of the laws on three terminals that satisfy the two inequalities of
  increasing functions of independent bits.
* `isolationExponent k` is the exponent of the isolation inequality for `k` terminals.
* `entropyEnvelope δ` is the largest root covariance of a law in `bondClosure (Fin 3)` with
  `μ (alone 0) = δ`.
-/

@[expose] public section

open BernoulliCube
open scoped Percolation.Partitions

namespace Percolation

/-! ### Three terminals -/

/-- For three terminals, `alone` is injective. -/
theorem alone_fin_three_injective : Function.Injective (alone : Fin 3 → Setoid (Fin 3)) := by
  have key : ∀ i j : Fin 3, (∀ x y, (x = y ∨ x ≠ i ∧ y ≠ i) ↔ (x = y ∨ x ≠ j ∧ y ≠ j)) → i = j := by
    decide
  exact fun i j h => key i j fun x y => by rw [← alone_rel, ← alone_rel, h]

/-- The finest partition of three terminals is not of the form `alone i`. -/
theorem alone_fin_three_ne_bot (i : Fin 3) : alone i ≠ ⊥ := by
  have key : ∀ i : Fin 3, ∃ x y, x ≠ y ∧ x ≠ i ∧ y ≠ i := by decide
  obtain ⟨x, y, hxy, hx, hy⟩ := key i
  exact fun h => hxy (h.le (alone_rel.2 (.inr ⟨hx, hy⟩)))

/-- The coarsest partition of three terminals is not of the form `alone i`. -/
theorem alone_fin_three_ne_top (i : Fin 3) : alone i ≠ ⊤ := by
  have key : ∀ i : Fin 3, ∃ x, x ≠ i := by decide
  obtain ⟨x, hx⟩ := key i
  exact fun h => (alone_rel.1 (h.ge (trivial : (⊤ : Setoid (Fin 3)) i x))).elim (hx ·.symm)
    fun h => h.1 rfl

/-- **The five partitions of three terminals.** -/
theorem setoid_fin_three_cases (π : Setoid (Fin 3)) : π = ⊥ ∨ π = ⊤ ∨ ∃ i, π = alone i := by
  classical
  have key : ∀ f : Fin 3 → Fin 3 → Bool, (∀ x, f x x) → (∀ x y, f x y → f y x) →
      (∀ x y z, f x y → f y z → f x z) → (∀ x y, f x y ↔ x = y) ∨ (∀ x y, f x y) ∨
        ∃ i, ∀ x y, f x y ↔ x = y ∨ x ≠ i ∧ y ≠ i := by
    decide +kernel
  rcases key (fun x y => decide (π x y)) (fun x => by simp)
    (fun x y h => by simpa using π.symm' (by simpa using h))
    (fun x y z h h' => by simpa using π.trans' (by simpa using h) (by simpa using h')) with
    h | h | ⟨i, h⟩
  · exact .inl (Setoid.ext fun x y => by simpa using h x y)
  · exact .inr (.inl (Setoid.ext fun x y => by simpa using h x y))
  · exact .inr (.inr ⟨i, Setoid.ext fun x y => by simpa using h x y⟩)

/-- A sum over the partitions of three terminals. -/
theorem sum_setoid_fin_three {M : Type*} [AddCommMonoid M] (f : Setoid (Fin 3) → M) :
    ∑ π, f π = f ⊥ + (f ⊤ + ∑ i, f (alone i)) := by
  have huniv : (Finset.univ : Finset (Setoid (Fin 3))) =
      insert ⊥ (insert ⊤ (Finset.univ.image alone)) := by
    ext π
    simpa [eq_comm] using setoid_fin_three_cases π
  rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_image alone_fin_three_injective.injOn]
  · simp [alone_fin_three_ne_top]
  · simp [bot_ne_top, alone_fin_three_ne_bot]

/-- `alone i ≤ alone j` exactly when `i = j`. -/
theorem alone_le_alone_iff_fin_three {i j : Fin 3} : alone i ≤ alone j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ le_rfl⟩
  have key : ∀ i j : Fin 3, (∀ x y, (x = y ∨ x ≠ i ∧ y ≠ i) → x = y ∨ x ≠ j ∧ y ≠ j) → i = j := by
    decide
  exact key i j fun x y hxy => alone_rel.1 (h (alone_rel.2 hxy))

section DistinctTerminals

variable {i j k : Fin 3}

/-- A sum over the partitions of three terminals, in the order of three distinct terminals. -/
theorem sum_setoid_fin_three_of_ne {M : Type*} [AddCommMonoid M] (f : Setoid (Fin 3) → M)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ π, f π = f ⊤ + f ⊥ + f (alone i) + f (alone j) + f (alone k) := by
  rw [sum_setoid_fin_three, Fin.sum_univ_three_of_ne hij hik hjk, add_left_comm]
  simp only [add_assoc]

/-- The block of two distinct terminals is the partition in which the third one is alone. -/
theorem block_pair_fin_three (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Setoid.block {i, j} = alone k := by
  have key : ∀ x, x ∈ ({i, j} : Set (Fin 3)) ↔ x ≠ k := fun x => by
    have h : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ x, (x = i ∨ x = j) ↔ x ≠ k := by
      decide
    simpa using h i j k hij hik hjk x
  exact Setoid.ext fun x y => by rw [Setoid.block_rel, alone_rel, key, key]

/-- A partition of three distinct terminals is `⊤` exactly when `i` is joined to `j` and `k`. -/
theorem setoid_fin_three_eq_top_iff {r : Setoid (Fin 3)} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : r = ⊤ ↔ r i j ∧ r i k := by
  have key : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ¬((i = j ∨ i ≠ l ∧ j ≠ l) ∧ (i = k ∨ i ≠ l ∧ k ≠ l)) := by
    decide
  refine ⟨fun h => h ▸ ⟨trivial, trivial⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  rcases setoid_fin_three_cases r with rfl | rfl | ⟨l, rfl⟩
  · exact absurd h₁ hij
  · rfl
  · exact (key i j k l hij hik hjk ⟨alone_rel.1 h₁, alone_rel.1 h₂⟩).elim

/-- A partition of three distinct terminals is `⊥` exactly when no two of them are joined. -/
theorem setoid_fin_three_eq_bot_iff {r : Setoid (Fin 3)} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : r = ⊥ ↔ ¬r i j ∧ ¬r i k ∧ ¬r j k := by
  have key : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → ¬(i = j ∨ i ≠ l ∧ j ≠ l) →
      ¬(i = k ∨ i ≠ l ∧ k ≠ l) → (j = k ∨ j ≠ l ∧ k ≠ l) := by
    decide
  refine ⟨fun h => h ▸ ⟨hij, hik, hjk⟩, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
  rcases setoid_fin_three_cases r with rfl | rfl | ⟨l, rfl⟩
  · rfl
  · exact (h₁ trivial).elim
  · exact (h₃ (alone_rel.2 (key i j k l hij hik hjk (h₁ <| alone_rel.2 ·)
      (h₂ <| alone_rel.2 ·)))).elim

/-- A partition of three distinct terminals is `alone i` exactly when `j ∼ k` and `i ≁ j`. -/
theorem setoid_fin_three_eq_alone_iff {r : Setoid (Fin 3)} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : r = alone i ↔ r j k ∧ ¬r i j := by
  have key : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → (j = k ∨ j ≠ l ∧ k ≠ l) →
      ¬(i = j ∨ i ≠ l ∧ j ≠ l) → l = i := by
    decide
  refine ⟨fun h => h ▸ ⟨alone_rel.2 (.inr ⟨hij.symm, hik.symm⟩), fun h => (alone_rel.1 h).elim
    hij fun h' => h'.1 rfl⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  rcases setoid_fin_three_cases r with rfl | rfl | ⟨l, rfl⟩
  · exact absurd h₁ hjk
  · exact (h₂ trivial).elim
  · rw [key i j k l hij hik hjk (alone_rel.1 h₁) fun h => h₂ (alone_rel.2 h)]

end DistinctTerminals

/-- For three terminals, `i` and `j` are joined in `⊤` and when the third terminal is alone. -/
theorem connProb_fin_three (μ : Setoid (Fin 3) → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : connProb μ i j = μ ⊤ + μ (alone k) := by
  have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      ∀ l, (i = j ∨ i ≠ l ∧ j ≠ l) ↔ l = k := by decide
  have h : ∀ l, i ≠ l ∧ j ≠ l ↔ l = k := fun l => by simpa [hij] using key i j k hij hik hjk l
  classical
  rw [connProb, lawProb, sum_setoid_fin_three]
  simp [Set.indicator_apply, hij, h]

/-- For three terminals, `i` is isolated in `⊥` and when it is alone. -/
theorem isolProb_fin_three (μ : Setoid (Fin 3) → ℝ) (i : Fin 3) :
    isolProb μ i = μ ⊥ + μ (alone i) := by
  have key : ∀ i l : Fin 3, (∀ j, i = j ∨ i ≠ l ∧ j ≠ l → j = i) ↔ l = i := by decide
  have htop : ∀ i : Fin 3, ¬∀ j, i = j := by decide
  classical
  rw [isolProb, lawProb, sum_setoid_fin_three]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, alone_rel, key]
  simp [eq_comm, htop]

/-- The covariance of the events that `i` is joined to `j` and that `i` is joined to `k`, for a law
on three terminals `i`, `j`, `k`. -/
noncomputable def rootCov (μ : Setoid (Fin 3) → ℝ) (i j k : Fin 3) : ℝ :=
  μ ⊤ - connProb μ i j * connProb μ i k

/-- Unfolding of `rootCov`. -/
theorem rootCov_def (μ : Setoid (Fin 3) → ℝ) (i j k : Fin 3) :
    rootCov μ i j k = μ ⊤ - connProb μ i j * connProb μ i k :=
  rfl

/-- The root covariance in the masses, for distinct `i`, `j`, `k`:
`μ ⊤ - (μ ⊤ + μ (alone k)) (μ ⊤ + μ (alone j))`. -/
theorem rootCov_fin_three (μ : Setoid (Fin 3) → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : rootCov μ i j k = μ ⊤ - (μ ⊤ + μ (alone k)) * (μ ⊤ + μ (alone j)) := by
  rw [rootCov_def, connProb_fin_three μ hij hik hjk, connProb_fin_three μ hik hij hjk.symm]

/-! ### Laws of networks with three terminals -/

section Networks

variable {V E : Type*} [Fintype E] [DecidableEq E] (G : Network V E) (t : Fin 3 → V) (p : E → ℝ)
  {i j k : Fin 3}

/-- The mass of `⊤` under the law of a network: `i` is joined to both other terminals. -/
theorem termLaw_fin_three_top (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    G.termLaw t p ⊤ = bernProb p {ω | G.conn ω (t i) (t j) ∧ G.conn ω (t i) (t k)} := by
  simp only [Network.termLaw_apply, setoid_fin_three_eq_top_iff hij hik hjk,
    Network.termPartition_apply]

/-- The mass of `⊥` under the law of a network: no two terminals are joined. -/
theorem termLaw_fin_three_bot (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    G.termLaw t p ⊥ = bernProb p
      {ω | ¬G.conn ω (t i) (t j) ∧ ¬G.conn ω (t i) (t k) ∧ ¬G.conn ω (t j) (t k)} := by
  simp only [Network.termLaw_apply, setoid_fin_three_eq_bot_iff hij hik hjk,
    Network.termPartition_apply]

/-- The mass of `alone i` under the law of a network. -/
theorem termLaw_alone (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    G.termLaw t p (alone i) = bernProb p {ω | G.conn ω (t j) (t k) ∧ ¬G.conn ω (t i) (t j)} := by
  simp only [Network.termLaw_apply, setoid_fin_three_eq_alone_iff hij hik hjk,
    Network.termPartition_apply]

/-- The root covariance of the law of a network is the covariance of two connection events. -/
theorem rootCov_termLaw (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rootCov (G.termLaw t p) i j k =
      bernCov p ({ω | G.conn ω (t i) (t j)}.indicator 1)
        ({ω | G.conn ω (t i) (t k)}.indicator 1) := by
  rw [bernCov_indicator_one, rootCov_def, connProb_termLaw, connProb_termLaw,
    termLaw_fin_three_top G t p hij hik hjk]
  rfl

/-- The root covariance is continuous in the law. -/
theorem continuous_rootCov (i j k : Fin 3) : Continuous fun μ => rootCov μ i j k :=
  (continuous_apply ⊤).sub ((continuous_connProb i j).mul (continuous_connProb i k))

end Networks

/-! ### Coordinates of a law on three terminals -/

section Coordinates

variable {μ ν : Setoid (Fin 3) → ℝ}

/-- A law on three terminals is determined by its five masses. -/
theorem eq_of_masses (hbot : μ ⊥ = ν ⊥) (htop : μ ⊤ = ν ⊤)
    (h : ∀ i, μ (alone i) = ν (alone i)) : μ = ν :=
  funext fun π => by
    rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
    exacts [hbot, htop, h i]

/-- **Isolation coordinates**: a law on three terminals is determined by its total mass, the mass
of `⊥`, and the isolation probabilities. -/
theorem eq_of_isolProb (hsum : ∑ π, μ π = ∑ π, ν π) (hbot : μ ⊥ = ν ⊥)
    (h : ∀ i, isolProb μ i = isolProb ν i) : μ = ν := by
  have halone : ∀ i, μ (alone i) = ν (alone i) := fun i => by
    have hi := h i
    rw [isolProb_fin_three, isolProb_fin_three] at hi
    linarith
  have hs := sum_setoid_fin_three μ
  have ht := sum_setoid_fin_three ν
  have hA : ∑ l, μ (alone l) = μ (alone 0) + μ (alone 1) + μ (alone 2) := Fin.sum_univ_three _
  have hB : ∑ l, ν (alone l) = ν (alone 0) + ν (alone 1) + ν (alone 2) := Fin.sum_univ_three _
  refine eq_of_masses hbot ?_ halone
  linarith [halone 0, halone 1, halone 2]

/-- **Connection coordinates**: a law on three terminals is determined by its total mass, the mass
of `⊤`, and the connection probabilities. -/
theorem eq_of_connProb (hsum : ∑ π, μ π = ∑ π, ν π) (htop : μ ⊤ = ν ⊤)
    (h₀₁ : connProb μ 0 1 = connProb ν 0 1) (h₀₂ : connProb μ 0 2 = connProb ν 0 2)
    (h₁₂ : connProb μ 1 2 = connProb ν 1 2) : μ = ν := by
  have a2 : μ (alone 2) = ν (alone 2) := by
    have e1 := connProb_fin_three μ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    have e2 := connProb_fin_three ν (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
    linarith
  have a1 : μ (alone 1) = ν (alone 1) := by
    have e1 := connProb_fin_three μ (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
    have e2 := connProb_fin_three ν (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
    linarith
  have a0 : μ (alone 0) = ν (alone 0) := by
    have e1 := connProb_fin_three μ (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
    have e2 := connProb_fin_three ν (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
    linarith
  have halone : ∀ i, μ (alone i) = ν (alone i) := fun i => by
    fin_cases i
    exacts [a0, a1, a2]
  have hs := sum_setoid_fin_three μ
  have ht := sum_setoid_fin_three ν
  have hA : ∑ l, μ (alone l) = μ (alone 0) + μ (alone 1) + μ (alone 2) := Fin.sum_univ_three _
  have hB : ∑ l, ν (alone l) = ν (alone 0) + ν (alone 1) + ν (alone 2) := Fin.sum_univ_three _
  refine eq_of_masses ?_ htop halone
  linarith

/-- The mass of `⊥` of a law on three terminals in connection coordinates. -/
theorem bot_eq_connProb :
    μ ⊥ = ∑ π, μ π - connProb μ 0 1 - connProb μ 0 2 - connProb μ 1 2 + 2 * μ ⊤ := by
  have hs := sum_setoid_fin_three μ
  have hA : ∑ l, μ (alone l) = μ (alone 0) + μ (alone 1) + μ (alone 2) := Fin.sum_univ_three _
  have e1 := connProb_fin_three μ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have e2 := connProb_fin_three μ (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
  have e3 := connProb_fin_three μ (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  linarith

/-- The root covariance of a law of total mass one: `v = s Iᵢ - xⱼ xₖ`. -/
theorem rootCov_eq_of_sum_eq_one (hsum : ∑ π, μ π = 1) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    rootCov μ i j k = μ ⊤ * isolProb μ i - μ (alone j) * μ (alone k) := by
  have hs := sum_setoid_fin_three μ
  have hA : ∑ l, μ (alone l) = μ (alone i) + μ (alone j) + μ (alone k) :=
    Fin.sum_univ_three_of_ne hij hik hjk _
  rw [hsum, hA] at hs
  rw [rootCov_fin_three μ hij hik hjk, isolProb_fin_three]
  linear_combination (μ ⊤) * hs

/-- The product of the three isolation probabilities in the masses of the law. -/
theorem prod_isolProb_eq (μ : Setoid (Fin 3) → ℝ) :
    isolProb μ 0 * isolProb μ 1 * isolProb μ 2 = ∏ l, (μ ⊥ + μ (alone l)) := by
  simp only [isolProb_fin_three, Fin.prod_univ_three]

/-- The product of the three connection probabilities in the masses of the law. -/
theorem prod_connProb_eq (μ : Setoid (Fin 3) → ℝ) :
    connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2 = ∏ l, (μ ⊤ + μ (alone l)) := by
  rw [connProb_fin_three μ (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
    connProb_fin_three μ (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide),
    connProb_fin_three μ (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide),
    Fin.prod_univ_three]
  ring

/-- The identity `a ^ 2 - ∏ (a + xᵢ) = a (a b - e₂) - e₃` when `a + ∑ xᵢ + b = 1`. -/
theorem sq_sub_prod_eq_of_sum_eq_one {a b : ℝ} {x : Fin 3 → ℝ} (hsum : a + ∑ i, x i + b = 1) :
    a ^ 2 - ∏ i, (a + x i) =
      a * (a * b - (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)) - x 0 * x 1 * x 2 := by
  rw [Fin.sum_univ_three] at hsum
  rw [Fin.prod_univ_three]
  linear_combination (-a ^ 2) * hsum

end Coordinates

/-! ### The cubic region -/

/-- **The cubic region.** Probability vectors `μ` on the partitions of three terminals such that
`x₀ x₁ + x₀ x₂ + x₁ x₂ ≤ μ ⊥ * μ ⊤` and `(m + x₀) (m + x₁) (m + x₂) ≤ m ^ 2`, where
`xᵢ = μ (alone i)` and `m = max (μ ⊥) (μ ⊤)`. -/
def cubicRegion : Set (Setoid (Fin 3) → ℝ) :=
  {μ | (∀ π, 0 ≤ μ π) ∧ ∑ π, μ π = 1 ∧
    μ (alone 0) * μ (alone 1) + μ (alone 0) * μ (alone 2) + μ (alone 1) * μ (alone 2) ≤ μ ⊥ * μ ⊤ ∧
    ∏ i, (max (μ ⊥) (μ ⊤) + μ (alone i)) ≤ max (μ ⊥) (μ ⊤) ^ 2}

/-- Membership in `cubicRegion`. -/
theorem mem_cubicRegion_iff {μ : Setoid (Fin 3) → ℝ} :
    μ ∈ cubicRegion ↔ (∀ π, 0 ≤ μ π) ∧ ∑ π, μ π = 1 ∧
      μ (alone 0) * μ (alone 1) + μ (alone 0) * μ (alone 2) + μ (alone 1) * μ (alone 2) ≤
        μ ⊥ * μ ⊤ ∧
      ∏ i, (max (μ ⊥) (μ ⊤) + μ (alone i)) ≤ max (μ ⊥) (μ ⊤) ^ 2 :=
  Iff.rfl

/-! ### Isolation exponents -/

/-- The exponents `s₂ = 2`, `s_k = k (s_{k-1} - 1 / (k - 1)) / (s_{k-1} + k - 3)` of the isolation
inequality for `k` terminals. The first values are `2`, `9 / 4`, `92 / 39`. For `k ≤ 1` the value
`2` is a convention that starts the recursion. -/
noncomputable def isolationExponent : ℕ → ℝ
  | 0 => 2
  | 1 => 2
  | k + 2 =>
    (k + 2) * (isolationExponent (k + 1) - 1 / (k + 1)) / (isolationExponent (k + 1) + k - 1)

/-- The exponent for two terminals. -/
theorem isolationExponent_two : isolationExponent 2 = 2 := by
  norm_num [isolationExponent]

/-- The recursion for the exponents. -/
theorem isolationExponent_add_two (k : ℕ) : isolationExponent (k + 2) =
    (k + 2) * (isolationExponent (k + 1) - 1 / (k + 1)) / (isolationExponent (k + 1) + k - 1) := by
  rw [isolationExponent]

/-! ### The entropy envelope -/

/-- The largest covariance of the events `0 ∼ 1` and `0 ∼ 2` under a law in `bondClosure (Fin 3)`
that gives the probability `δ` to the event that `1` and `2` are joined and `0` is alone. -/
noncomputable def entropyEnvelope (δ : ℝ) : ℝ :=
  sSup ((fun μ => rootCov μ 0 1 2) '' {μ | μ ∈ bondClosure (Fin 3) ∧ μ (alone 0) = δ})

/-- Unfolding of `entropyEnvelope`. -/
theorem entropyEnvelope_def (δ : ℝ) : entropyEnvelope δ =
    sSup ((fun μ => rootCov μ 0 1 2) '' {μ | μ ∈ bondClosure (Fin 3) ∧ μ (alone 0) = δ}) :=
  rfl

end Percolation
