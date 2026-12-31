/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Percolation.Giant.Defs
public import Percolation.Network.CrossingRate
public import Percolation.Tools.Order.SetoidSeparator

/-!
# Concentration, crossing rates and mergers of open clusters

The eight statements of `GUIDE.md` §8. The merger operation is the pullback of a single
block on the quotient. No estimates about random networks enter the definitions.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Filter Topology

namespace Percolation

universe u v

/-- Uniform variance and two-sided tail bounds for a function with mergers capped by `a`. -/
def CappedMergerConcentration : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E), G.IsBond →
    ∀ {p : E → ℝ}, IsBias p → ∀ {w : V → ℝ}, IsProbWeight w → ∀ {a : ℝ}, 0 ≤ a →
      ∀ {F : Setoid V → ℝ}, HasCappedMergers G w a F →
        bernCov p (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ≤ 11 * a ∧
          ∀ u : ℝ, bernProb p {ω | u ≤ |F (G.conn ω) - bernExp p fun ω => F (G.conn ω)|} ≤
            4 * Real.exp (-(u / (6 * √a)))

/-- Variance of the sum of the `k` largest masses and a matching order on fair stars. -/
def TopMassVariance : Prop :=
  (∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E),
    G.IsBond → ∀ {p : E → ℝ}, IsBias p → ∀ {w : V → ℝ}, IsProbWeight w → ∀ k : ℕ,
      bernCov p (fun ω => (G.conn ω).topMass w k) (fun ω => (G.conn ω).topMass w k) ≤
        800 * bernExp p (fun ω => (G.conn ω).nthMass w (k + 1))) ∧
  ∀ {k : ℕ}, 1 ≤ k → ∀ {t : ℝ}, 0 < t → (k + 1) * t ≤ 1 → ∃ M : ℕ,
    let G : Network (Option (Fin M)) (Fin M) := ⟨fun i => {none, some i}⟩
    let w : Option (Fin M) → ℝ := fun _ => 1 / (M + 1)
    bernExp (fun _ => 1 / 2) (fun ω => (G.conn ω).nthMass w (k + 1)) ≤ t ∧
      t / 64 ≤ bernCov (fun _ => 1 / 2) (fun ω => (G.conn ω).topMass w k)
        (fun ω => (G.conn ω).topMass w k)

/-! ### Tightness of the largest cluster -/

/-- **Tightness of the largest cluster** (catalog Theorem 5.4; Hutchcroft's universal tightness,
for weights on the vertices), in every multigraph:

* the tail is submultiplicative, `P(L₁ ≥ (2 k + 1) s) ≤ P(L₁ ≥ s) ^ (k + 1)`;
* the lower tail is `P(L₁ < δ E L₁) ≤ 2 δ / (1 + δ)`.

The tail and the mean in terms of a quantile, `P(L₁ > M) ≤ q` giving
`P(L₁ > (2 k + 1) M) ≤ q ^ (k + 1)` and `(1 - q) E L₁ ≤ (1 + q) M`, are library theorems
(`Network.bernProb_nthMass_one_gt_le_pow`, `Network.one_sub_mul_bernExp_nthMass_one_le`). -/
def GiantTightness : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E), G.IsBond →
    ∀ {p : E → ℝ}, IsBias p → ∀ {w : V → ℝ}, (∀ v, 0 ≤ w v) →
      (∀ {s : ℝ}, 0 < s → ∀ k : ℕ,
        bernProb p {ω | (2 * k + 1) * s ≤ (G.conn ω).nthMass w 1} ≤
          bernProb p {ω | s ≤ (G.conn ω).nthMass w 1} ^ (k + 1)) ∧
      ∀ {δ : ℝ}, 0 ≤ δ →
        bernProb p {ω | (G.conn ω).nthMass w 1 < δ * bernExp p fun ω => (G.conn ω).nthMass w 1} ≤
          2 * δ / (1 + δ)

/-- Second moment of the crossing rates above a threshold, including zero. -/
def CrossingRateSecondMoment : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E), G.IsBond →
    ∀ {r : E → ℝ}, (∀ e, 0 ≤ r e) → ∀ {s : ℝ}, 0 ≤ s →
      bernExp (rateBias r) (fun ω => ∑ P ∈ (G.conn ω).classPairs with
          s ≤ G.crossingRate r (G.conn ω) P, G.crossingRate r (G.conn ω) P ^ 2) ≤
        32 * (∑ e, r e) * Real.exp (-(5 * max ((Real.posLog s / 9800) ^ (3 / 5 : ℝ) - 1) 0))

/-- Merger Poincaré for bonds and its failure for a single fair three-vertex hyperedge. -/
def MergerPoincare : Prop :=
  (∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E] {G : Network V E},
    G.IsBond → ∀ {p : E → ℝ}, IsBias p → ∀ F : Setoid V → ℝ,
      bernCov p (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ≤ 10 ^ 6 * bernExp p fun ω =>
        open Classical in
        ∑ P ∈ (G.conn ω).classPairs with ∃ e, 0 < p e ∧ G.Crosses (G.conn ω) e P,
          (F ((G.conn ω).mergePair P) - F (G.conn ω)) ^ 2) ∧
  ∃ (G : Network (Fin 3) Unit) (F : Setoid (Fin 3) → ℝ), G.members () = univ ∧
    0 < bernCov (fun _ => 1 / 2) (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ∧
      ∀ ω, ∀ P ∈ (G.conn ω).classPairs, F ((G.conn ω).mergePair P) = F (G.conn ω)

/-- The annealed four-point inequality as a quadratic form on real matrices. Even for
uniform product weights the exponent of the crossing probability cannot exceed one. -/
def AnnealedFourPoint : Prop :=
  (∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E),
    G.IsBond → ∀ {p : E → ℝ}, IsBias p → ∀ m : V → V → ℝ,
      ∑ a, ∑ b, ∑ c, ∑ d, m a b * m c d *
          (bernProb p {ω | G.conn ω a b ∧ G.conn ω c d} -
            bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω c d}) ≤
        10 ^ 6 * (∑ a, ∑ b, ∑ c, ∑ d, m a b * m c d *
          (bernProb p {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} +
            bernProb p {ω | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b}))) ∧
  ∀ {α : ℝ}, 1 < α → ∀ C : ℝ,
    ∃ (G : Network (Fin 2) Unit) (p : Unit → ℝ),
      G.IsBond ∧ IsBias p ∧
      let w : Fin 2 → ℝ := fun _ => 1 / 2
      C * (∑ a, ∑ b, ∑ c, ∑ d, w a * w b * w c * w d *
        (bernProb p {ω | G.conn ω a c ∧ G.conn ω b d ∧ ¬G.conn ω a b} +
          bernProb p {ω | G.conn ω a d ∧ G.conn ω b c ∧ ¬G.conn ω a b})) ^ α <
        ∑ a, ∑ b, ∑ c, ∑ d, w a * w b * w c * w d *
          (bernProb p {ω | G.conn ω a b ∧ G.conn ω c d} -
            bernProb p {ω | G.conn ω a b} * bernProb p {ω | G.conn ω c d})

/-! ### Exponential clocks and Aldous's Conjecture 3.2 -/

/-- **Aldous's Conjecture 3.2 fails at every level**: one sequence of trees satisfies all hypotheses
of the conjecture, even with second largest clusters that are small with certainty, while for
every level `s ∈ (0, 1)` the variance of the hitting time of `s` is at least `1 / 25` infinitely
often. (Passing to a subsequence gives, for each level, a sequence along which the variance stays
above `1 / 25`: `exists_aldous_counterexample`.) -/
def AldousConjectureFails : Prop :=
  ∃ A : ℕ → ClockGraph, IsAldousSequence A ∧ (∀ n v, (A n).graph.cycleRank v = 0) ∧
    (∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ n t ξ, (A n).fraction 2 t ξ ≤ η n) ∧
      ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∃ᶠ n in atTop, 1 / 25 ≤ Var[(A n).hittingTime s; (A n).law]

/-- **Corrected form of Aldous's Conjecture 3.2**: let the mean curves `t ↦ E L₁(t)` of a sequence
of graphs converge pointwise to a function `m` with limit `1` at infinity, and let `sup_t E L₂(t)`
tend to `0`. Then the variance of the hitting time of `s ∈ (0, 1)` tends to `0`, if `m` takes the
value `s` at most once. -/
def AldousCorrected : Prop :=
  ∀ {A : ℕ → ClockGraph} {κ : ℕ → ℝ}, Tendsto κ atTop (𝓝 0) →
    (∀ n t, 0 ≤ t → ∫ ξ, (A n).fraction 2 t ξ ∂(A n).law ≤ κ n) → ∀ {m : ℝ → ℝ},
      (∀ t, 0 ≤ t → Tendsto (fun n => (A n).meanFraction t) atTop (𝓝 (m t))) →
        Tendsto m atTop (𝓝 1) → ∀ {s : ℝ}, s ∈ Set.Ioo 0 1 → {t | 0 ≤ t ∧ m t = s}.Subsingleton →
          Tendsto (fun n => Var[(A n).hittingTime s; (A n).law]) atTop (𝓝 0)

end Percolation
