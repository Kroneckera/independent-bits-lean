/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import PosetLaws.ImageLaws
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Percolation.Network.Cluster
public import Percolation.ThreePoint.Defs

/-!
# Statements on three terminals

Outline: `GUIDE.md` §7.9.

The headline theorems of this part are recorded here as `def … : Prop`, without proofs. This file
imports only definitions, and `PercolationChallenge.lean` tests the proofs of
`Percolation.ThreePoint.Main` against it.

* Isolation: the golden-ratio exponent for any number of terminals, and the weighted form for
  three.
* Reverse Harris: the sharp constant `3 / 2` for two far terminals, and the bounds `2 - 1 / m`
  and `4` for `m` far terminals.
* The root covariance `v ^ 2 ≤ 3 p q δ` and the star ratio
  `s ^ 2 (2 - o) ≤ (9 / 4) P_{ab} P_{ac} P_{bc}`.
* The entropy bound for the root covariance, and the entropy constant `Λ`.
* The exact set of the laws of site percolation on three terminals.
* The laws of finite bond networks form a closed set only for at most two terminals; the hierarchy
  of hyperedge sizes is strict; site laws and image laws have the same closure exactly up to three
  terminals.

The intermediate or special forms (the isolation exponents `s_k`, the refined reverse Harris
inequality, the two-pair entropy bound, the refutation of the Harris–entropy bound, the graph cubic,
semialgebraicity and decidability on three terminals, the small networks for the bond laws of
three terminals, the separation of `K_3` from the site laws, improvable extreme masses, the rank
bound, nonconvexity) are library theorems.

A law on three terminals is a function `μ` on `Setoid (Fin 3)`. The probabilities of the five
partitions are `μ ⊥`, `μ (alone 0)`, `μ (alone 1)`, `μ (alone 2)`, `μ ⊤`. The law of a bond network
with the terminals `t : Fin 3 → V` belongs to `bondClosure (Fin 3)`, so every statement on
`bondClosure (Fin 3)` holds for three arbitrary vertices of a finite multigraph.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions goldenRatio
open PosetLaws

namespace Percolation

universe u v

/-! ### Isolation inequalities -/

/-- **Isolation inequality with the golden ratio**, for bond percolation and any number of
terminals: the product of the probabilities that a terminal is isolated from the others is at least
`o ^ (φ ^ 2)`, where `o` is the probability that all terminals are pairwise disconnected and
`φ ^ 2 = (3 + √5) / 2`. The exponent does not depend on the number of terminals. The inequality
fails for hyperedges: one hyperedge that contains three terminals and is open with probability
`1 / 2` has `∏ᵢ Iᵢ = 1 / 8 < o ^ (φ ^ 2)` (`exists_mem_hyperLaws_prod_isolProb_lt`). For
`k` terminals the smaller exponent `s_k` suffices (`isolProb_isolationExponent`); the `s_k` increase
strictly to `φ ^ 2`. -/
def IsolationGoldenRatio : Prop :=
  ∀ {T : Type u} [Fintype T] {μ : Setoid T → ℝ}, μ ∈ bondClosure T →
    μ ⊥ ^ (φ ^ 2) ≤ ∏ i, isolProb μ i

/-- **Weighted isolation potentials** for three terminals in bond percolation. The exponents
`α = 1`, `β = γ = 3 / 2` give `o ^ 6 ≤ Iᵢ ^ 2 * Iⱼ ^ 3 * Iₖ ^ 3` and the refined reverse Harris
inequality (`Network.reverseHarris_refined`); the product over the three choices of `i` is
`o ^ (9 / 4) ≤ I_a I_b I_c` (`isolProb_isolationExponent`, `isolationExponent_three`). -/
def WeightedIsolation : Prop :=
  ∀ {μ : Setoid (Fin 3) → ℝ}, μ ∈ bondClosure (Fin 3) →
    ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → ∀ {α β γ : ℝ}, 0 ≤ α → 0 < β → 0 < γ →
      α * (β ^ 2 + β * γ + γ ^ 2) ≤ β * γ * (β + γ) →
        μ ⊥ ^ (β + γ) ≤ isolProb μ i ^ α * isolProb μ j ^ β * isolProb μ k ^ γ

/-! ### Reverse Harris inequalities -/

/-- **The reverse Harris constants** of bond percolation.

* *Two far terminals*: the increasing event `Y` that `x` is joined to `c` or `d` and the
  decreasing event `U` that `c` and `d` are not joined satisfy `P(Y) P(U) ≤ (3 / 2) P(Y ∩ U)`.
* *Any number of far terminals*: for the events that `x` is joined to `S` and that the vertices
  of `S` are pairwise disconnected, the constant `4` suffices.
* *Lower bound*: for `m` far terminals no constant below `2 - 1 / m` is possible (the root is
  `none`). For `m = 2` this is `3 / 2`, so `C^{rH}_2 = 3 / 2` and `2 - 1 / m ≤ C^{rH}_m ≤ 4`. -/
def ReverseHarrisConstants : Prop :=
  (∀ {V : Type u} {E : Type v} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E),
    G.IsBond → ∀ {p : E → ℝ}, IsBias p → ∀ x c d : V,
      bernProb p {ω | G.conn ω x c ∨ G.conn ω x d} * bernProb p {ω | ¬G.conn ω c d} ≤
        3 / 2 * bernProb p {ω | (G.conn ω x c ∨ G.conn ω x d) ∧ ¬G.conn ω c d}) ∧
  (∀ {V : Type u} {E : Type v} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E),
    G.IsBond → ∀ {p : E → ℝ}, IsBias p → ∀ (x : V) (S : Finset V),
      bernProb p {ω | ∃ v ∈ S, G.conn ω x v} *
          bernProb p {ω | (S : Set V).Pairwise fun v w => ¬G.conn ω v w} ≤
        4 * bernProb p {ω | (∃ v ∈ S, G.conn ω x v) ∧
          (S : Set V).Pairwise fun v w => ¬G.conn ω v w}) ∧
  ∀ {m : ℕ}, 1 ≤ m → ∀ {C : ℝ}, C < 2 - 1 / m → ∃ μ ∈ bondLaws (Option (Fin m)),
    C * lawProb μ {π | (∃ i, π none (some i)) ∧ Pairwise fun i j => ¬π (some i) (some j)} <
      lawProb μ {π | ∃ i, π none (some i)} *
        lawProb μ {π | Pairwise fun i j => ¬π (some i) (some j)}

/-! ### The root covariance and the star ratio -/

/-- **Root covariance and the defect**: in bond percolation the covariance `v` of `a ∼ b` and
`a ∼ c` satisfies `v ^ 2 ≤ 3 p q δ`, where `p = P(a ∼ b)`, `q = P(a ∼ c)`, and `δ` is the
probability that `b` and `c` are joined and not joined to `a`. The bound is multiplicative in `p`
and `q`, so it is incomparable with the entropy bound `v ≤ 4 δ log (1 / δ)` of
`EntropyBound` and much stronger when `p` and `q` are small; it is the analogue of the
star ratio. The best constant `K` in `v ^ 2 ≤ K p q δ` is open: `K ≤ 3` is this statement, and the
lower bound `1.1689 < K` of the catalog (Theorem 3.8) is computer-assisted and not formalized. -/
def RootCovariance : Prop :=
  ∀ {V : Type u} {E : Type v} [Finite V] [Fintype E] [DecidableEq E] (G : Network V E),
    G.IsBond → ∀ {p : E → ℝ}, IsBias p → ∀ a b c : V,
      bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1) ^ 2 ≤
        3 * bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω a c} *
          bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}

/-- **Star ratio**: for three terminals in bond percolation,
`P(abc) ^ 2 * (2 - P(a|b|c)) ≤ (9 / 4) * P(ab) * P(ac) * P(bc)`. In particular
`P(abc) ≤ (3 / 2) * √(P(ab) P(ac) P(bc))` (`top_le_of_mem_bondClosure`), so the star-ratio constant
satisfies `C₃ ≤ 3 / 2` (`starRatioConst_le_three_halves`). -/
def StarRatio : Prop :=
  ∀ {μ : Setoid (Fin 3) → ℝ}, μ ∈ bondClosure (Fin 3) →
    μ ⊤ ^ 2 * (2 - μ ⊥) ≤ 9 / 4 * (connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2)

/-- **Entropy bound for the root covariance.** Let `v` be the covariance of `a ∼ b` and `a ∼ c`,
`δ = P(b ∼ c, a ≁ b)`, and `t` the probability that `b ∼ c` after the edges at `a` have been
closed.

* *Networks*: in bond percolation with any biases, `0 ≤ v ≤ 4 δ log (t / δ)`; at `δ = 0` this
  says `v = 0`. The longer form `v ≤ δ (q + c₁ log (t / δ) + c₂ log (1 - q))` with `q = P(a ∼ b)`,
  `c₂ > 2` and `c₁ ≥ c₂ + 1 / (c₂ - 2)` is `Network.bernCov_conn_le_entropy`.
* *The closed law space*: `0 ≤ v ≤ 4 δ log (1 / δ)` on `bondClosure (Fin 3)`, for each root.

The bound fails for hyperedges: one fair hyperedge that contains `a, b, c` has `δ = 0` and
`v = 1 / 4` (`hyperedge_bernProb_eq_zero_bernCov_eq`). -/
def EntropyBound : Prop :=
  (∀ {V : Type u} {E : Type v} [DecidableEq V] [Finite V] [Fintype E] [DecidableEq E]
    (G : Network V E), G.IsBond → ∀ {p : E → ℝ}, IsBias p → ∀ a b c : V,
      let v := bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω a c}.indicator 1)
      let δ := bernProb p {ω | G.conn ω b c ∧ ¬G.conn ω a b}
      let t := bernProb p {ω | G.conn (G.avoid {a} ω) b c}
      0 ≤ v ∧ v ≤ 4 * δ * Real.log (t / δ)) ∧
  ∀ {μ : Setoid (Fin 3) → ℝ}, μ ∈ bondClosure (Fin 3) →
    ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      0 ≤ rootCov μ i j k ∧ rootCov μ i j k ≤ 4 * Real.negMulLog (μ (alone i))

/-- **The entropy constant**: there is `Λ` with `1 / 4 ≤ Λ ≤ 4` such that the largest root
covariance at the defect `δ` (`entropyEnvelope δ`) is asymptotic to `Λ δ log (1 / δ)` as `δ → 0⁺`,
and `v ≤ δ (1 + Λ log (1 / δ))` for every law of `bondClosure (Fin 3)` with `δ > 0`. The limit
determines `Λ`, so the sharper bounds of `EntropyConstantBounds` are for the same number. -/
def EntropyConstant : Prop :=
  ∃ Λ : ℝ, 1 / 4 ≤ Λ ∧ Λ ≤ 4 ∧
    (∀ μ ∈ bondClosure (Fin 3), 0 < μ (alone 0) →
      rootCov μ 0 1 2 ≤ μ (alone 0) * (1 + Λ * Real.log (1 / μ (alone 0)))) ∧
    Tendsto (fun δ => entropyEnvelope δ / (δ * Real.log (1 / δ))) (𝓝[>] 0) (𝓝 Λ)

/-- **Bounds for the entropy constant**: the number `Λ` of `EntropyConstant` lies in `[1, 2]`. The
lower bound comes from networks with many layers, the upper bound from an exploration in which the
open pivotal edges have a budget. The value of `Λ` is open. -/
def EntropyConstantBounds : Prop :=
  ∃ Λ : ℝ, 1 ≤ Λ ∧ Λ ≤ 2 ∧
    (∀ μ ∈ bondClosure (Fin 3), 0 < μ (alone 0) →
      rootCov μ 0 1 2 ≤ μ (alone 0) * (1 + Λ * Real.log (1 / μ (alone 0)))) ∧
    Tendsto (fun δ => entropyEnvelope δ / (δ * Real.log (1 / δ))) (𝓝[>] 0) (𝓝 Λ)

/-! ### The set of laws of three terminals -/

/-- **The laws of site percolation on three terminals** form the cubic region (`cubicRegion`), and
so do the laws of hyperedge networks (`siteLaws_eq_hyperLaws`) and of increasing functions of
independent bits (`finiteImageLaws_fin_three`). In readable form: a law with nonnegative masses
`o = P(a|b|c)`, `s = P(abc)`, `x_i` of total one and `0 < max(o, s)` lies in the region exactly when
`I_a I_b I_c ≤ o ^ 2` if `s ≤ o` (`mem_cubicRegion_iff_isolProb`), and exactly when
`P_ab P_ac P_bc ≤ s ^ 2` if `o ≤ s` (`mem_cubicRegion_iff_connProb`). Consequences are library
theorems: the graph cubic on `bondClosure (Fin 3)` (`isolProb_prod_le_or_connProb_prod_le`),
semialgebraicity (`isSemialgebraicSet_siteLaws_fin_three`), and decidability of nonnegativity of
integer polynomials (`computablePred_forall_mem_siteLaws_fin_three_nonneg`). -/
def SiteLawsThree : Prop :=
  siteLaws (Fin 3) = cubicRegion

/-! ### Finite networks, limits, and larger hyperedges -/

/-- **The laws of finite bond networks form a closed set only for at most two terminals.** -/
def BondLawsClosedIff : Prop :=
  ∀ (T : Type u) [Finite T], IsClosed (bondLaws T) ↔ Nat.card T ≤ 2

/-- **Every hyperedge size up to the number of terminals gives new laws**, also after passing to the
closure: the closures of the laws of networks whose hyperedges have at most `k` members increase
strictly for `2 ≤ k < |T|`. The first one is `bondClosure T` (`rankLaws_two`), so at `|T| = 3` this
gives `K_3 ⊊ S_3` (`bondClosure_ssubset_siteLaws`). The separating inequality is
`o s ≤ (n - 2) (1 - o - s)` for hyperedges with fewer than `n = |T|` members
(`mul_le_of_mem_closure_rankLaws`), which one fair hyperedge on all terminals violates
(`exists_mem_rankLaws_half`); for smaller `k` it is applied to `k + 1` of the terminals. -/
def HyperedgeRankStrict : Prop :=
  ∀ (T : Type u) [Finite T] {k : ℕ}, 2 ≤ k → k < Nat.card T →
    closure (rankLaws T k) ⊂ closure (rankLaws T (k + 1))

/-- **Site laws and image laws have the same closure exactly up to three terminals**: for a finite
set `T` of terminals, the closure of the laws of site percolation (equivalently, of hyperedge
networks) equals the closure of the laws of increasing functions of independent bits with values in
the partitions of `T` exactly when `|T| ≤ 3`. For `|T| ≤ 3` the two sets are even equal
(`finiteImageLaws_eq_siteLaws`). -/
def SiteLawsEqImageLawsIff : Prop :=
  ∀ (T : Type u) [Finite T],
    closure (siteLaws T) = closure (finiteImageLaws (Setoid T)) ↔ Nat.card T ≤ 3

end Percolation
