/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.ScreenSupport
public import Percolation.Influence.Clock.Step.AveragePayment

/-!
# Constructing a screen at a sampled multiplier

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory Percolation.Influence.Clock
open scoped ENNReal

namespace Percolation.Influence.Clock

variable {L V E : Type*} [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {G : Network V E} {a b : V} {M : Model L V E}
  {nd : ClockNode M G a b} {t : Timing} {U : L → Speed E} {H : Selection t M nd.state U}
variable {p : DelayParameters} {h θ τ : ℝ} {all : Bool}
  {miss : Bool → L → ℝ → List (E × ℝ) → ℝ}
  {z : Bool} {γ : ArmState L V E}

/-- From a successful promoted prefix and the clock modulus, build the pointwise screen
comparison on the whole support. -/
theorem Selection.screen_pass (H : Selection t M nd.state U) (hγ : 0 < nd.armDensity z γ)
    (h : ℝ) (all : Bool) (hc : 0 ≤ p.shift) (hs : SpeedStable (U γ.label) p.shift)
    (P : Pass E) {b₀ l ξ : ℝ} (hl : b₀ ≤ l) (hx : 0 ≤ ξ)
    (hp : ∀ W N : ℕ → ℝ, (∀ i, 0 ≤ W i) → (∀ i, N i ∈ Set.Ioo (0 : ℝ) 1) →
      ∀ lo rem : List (E × ℝ), let q := (γ.search G nd.state all).run (threshIdx h l) W N
      (∀ r ∈ rem, 0 < q.2.1 r.1) →
      γ.Success G nd.state.eqv (if z then b else a) (wordOccupied (q.1 ++ rem)) →
      P l ξ (promoted (ξ * Real.exp (-l)) q.1 lo rem)) :
    let A := nd.armTest t U h z γ
    let s := γ.search G nd.state all
    let u := ξ * Real.exp (-l)
    ∀ W N : ℕ → ℝ, (∀ i, 0 ≤ W i) → (∀ i, N i ∈ Set.Ioo (0 : ℝ) 1) →
      let q := s.run (threshIdx h l) W N
      ∀ lo rem : List (E × ℝ),
        (∀ y ∈ lo, 0 < u * (s.rate y.1 - q.2.1 y.1) ∧ y.2 ∈ Set.Ioo (0 : ℝ) 1) →
        (∀ y ∈ rem, 0 < q.2.1 y.1 ∧ y.2 ∈ Set.Ioo (0 : ℝ) 1) →
        let w := promoted u q.1 lo rem
        A.alive b₀ l (q.1 ++ rem) ≠ 0 → P l ξ w ∧
          A.alive b₀ l (q.1 ++ rem) ≤ ENNReal.ofReal (Real.exp (ξ * p.shift / t.budget)) *
            A.alive b₀ l w := by
  intro A s u W N hW hN q lo rem hlo hrem w hA
  have hsucc := nd.success_of_alive z γ t U h b₀ l (q.1 ++ rem) hA
  have hpos : ∀ r ∈ rem, 0 < q.2.1 r.1 := fun r hr => (hrem r hr).1
  exact ⟨hp W N hW hN lo rem hpos hsucc,
    H.alive_promoted hγ all h hc hs hl hx W N hN lo rem hlo⟩

/-- An upper bound on multiplier and lower bound on age ensure an admissible thinning. -/
theorem multiplier_range {a b l : ℝ} (ha : 0 ≤ a) (hb : b ≤ 5 / 4) (hl : 10 ≤ l) :
    ∀ᵐ ξ ∂offsetLaw a b, 0 ≤ ξ ∧ ξ * Real.exp (-l) < 1 := by
  filter_upwards [ae_offsetLaw a b] with ξ hξ
  have hx0 : 0 ≤ ξ := ha.trans hξ.1.le
  have hexp : Real.exp (-l) ≤ 1 / 11 := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by norm_num)
    linarith [Real.add_one_le_exp l]
  have hmul : ξ * Real.exp (-l) ≤ ξ * (1 / 11) := mul_le_mul_of_nonneg_left hexp hx0
  exact ⟨hx0, by linarith [hξ.2]⟩

/-- The exponential comparison factor is at most one at nonnegative score. -/
theorem discount_bound {p : DelayParameters} {t : Timing} (hw : 0 < t.budget)
    (hc : 0 ≤ p.shift) (ha : 0 ≤ p.linear) (hb : 0 ≤ p.quadratic) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (x : ℝ) (hx : 0 ≤ x) : p.discount t ξ x ≤ 1 := by
  have hlin : 0 ≤ p.linear * x + p.shift / t.budget :=
    add_nonneg (mul_nonneg ha hx) (div_nonneg hc hw.le)
  have hexp : 0 ≤ ξ * (p.linear * x + p.shift / t.budget) + p.quadratic * ξ ^ 2 :=
    add_nonneg (mul_nonneg hξ hlin) (mul_nonneg hb (sq_nonneg ξ))
  unfold DelayParameters.discount
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hexp)

end Percolation.Influence.Clock
