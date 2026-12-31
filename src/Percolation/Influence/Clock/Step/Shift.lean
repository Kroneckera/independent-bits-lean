/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.Clock.Step.SpeedStable
public import Percolation.Influence.Clock.Step.Later

/-!
# The shift estimate in the selected search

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

omit [Fintype E] [DecidableEq E] in
/-- A displacement of `ξ exp(-l)` costs at most `C ξ` in cumulative time. -/
theorem SpeedStable.spent_le {u : Speed E} {C ξ b₀ l : ℝ} (hs : SpeedStable u C)
    (hm : Measurable fun q : ℝ × Placement E => u q.2.word q.1)
    (hb : ∀ w r, u w r ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ C) (hx : 0 ≤ ξ) (hl : b₀ ≤ l)
    {pre lo rem : List (E × ℝ)} (hp : ∀ q ∈ pre, q.2 ∈ Set.Ioo (0 : ℝ) 1)
    (ho : ∀ q ∈ lo, q.2 ∈ Set.Ioo (0 : ℝ) 1) :
    spent u (promoted (ξ * Real.exp (-l)) pre lo rem) b₀ l ≤ spent u (pre ++ rem) b₀ l + ξ * C := by
  have hv : 0 ≤ ξ * Real.exp (-l) := mul_nonneg hx (Real.exp_pos _).le
  have hmeas : ∀ w : List (E × ℝ), Measurable (u w) := fun w => by
    have hm' := hm.comp (measurable_prodMk_right (y := Placement.ofWord w))
    simpa only [Function.comp_def, Placement.word_ofWord] using hm'
  have key := spent_shift_le (U := u) (w := pre ++ rem)
    (w' := promoted (ξ * Real.exp (-l)) pre lo rem) (u := ξ * Real.exp (-l)) (C := C) hl hc hv
    (hmeas _) (hmeas _) (fun r => hb _ r) (fun r => hb _ r)
    (fun r => (hs _ hv pre lo rem hp ho r).2)
  have he : C * (ξ * Real.exp (-l)) * Real.exp l = ξ * C := by
    calc C * (ξ * Real.exp (-l)) * Real.exp l = ξ * C * (Real.exp (-l) * Real.exp l) := by ring
      _ = ξ * C := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [he] at key
  exact key

/-- Comparison of an event weight with an exponentially weighted endpoint density. -/
private theorem event_mul_ofReal_le {e e' : ℝ≥0∞} {x y c : ℝ} (he : e ≤ e')
    (hc : 0 ≤ c) (hxy : x ≤ c * y) :
    e * ENNReal.ofReal x ≤ ENNReal.ofReal c * (e' * ENNReal.ofReal y) := by
  calc e * ENNReal.ofReal x ≤ e' * ENNReal.ofReal (c * y) :=
        mul_le_mul' he (ENNReal.ofReal_le_ofReal hxy)
    _ = ENNReal.ofReal c * (e' * ENNReal.ofReal y) := by
        rw [ENNReal.ofReal_mul hc]
        ring

/-- At the sampled endpoint the accumulated age correction is uniform over earlier thresholds. -/
theorem Selection.promotable (H : Selection t M nd.state U) (hγ : 0 < nd.armDensity z γ)
    (all : Bool) (h : ℝ) (hc : 0 ≤ p.shift) (hs : SpeedStable (U γ.label) p.shift) (b₀ : ℝ) :
    (nd.armTest t U h z γ).Promotable (γ.search G nd.state all) p b₀ := by
  intro l _ d hd _ u W M _ hM q lo rem hlo _
  have hd0 : 0 ≤ d.1 := InWindow.duration_nonneg hd H.cut
  have hp := γ.run_marks G nd.state all (threshIdx h l) W M hM
  have hsp := hs.spent_le (H.measurable γ.label) (H.bounds γ.label) hc (ξ := 1) zero_le_one
    (b₀ := b₀) (l := b₀ + d.1) (rem := rem) (by linarith) hp (fun z hz => (hlo z hz).2)
  simp only [one_mul] at hsp
  have hew := endpointWeight_shift_le (U := U γ.label) (x := (b₀, d)) (w := q.1 ++ rem)
    (w' := promoted u q.1 lo rem) (lt_of_lt_of_le zero_lt_one H.budget)
    ((H.bounds γ.label _ _).1)
    (hs u (Real.exp_pos _).le q.1 lo rem hp (fun z hz => (hlo z hz).2) _).1 hsp
  have joint : (nd.armTest t U h z γ).event (q.1 ++ rem) ≤
      (nd.armTest t U h z γ).event (promoted u q.1 lo rem) :=
    nd.joint_le_promoted hγ t U h all (threshIdx h l) W M u lo rem (fun z hz => (hlo z hz).1)
  exact event_mul_ofReal_le joint (Real.exp_pos _).le hew

/-- At each earlier test the shift scales linearly with the multiplier. -/
theorem Selection.alive_promoted (H : Selection t M nd.state U) (hγ : 0 < nd.armDensity z γ)
    (all : Bool) (h : ℝ) (hc : 0 ≤ p.shift) (hs : SpeedStable (U γ.label) p.shift)
    {b₀ l ξ : ℝ} (hl : b₀ ≤ l) (hx : 0 ≤ ξ) (W N : ℕ → ℝ) (hN : ∀ i, N i ∈ Set.Ioo (0 : ℝ) 1)
    (lo rem : List (E × ℝ)) :
    let u := ξ * Real.exp (-l)
    let A := nd.armTest t U h z γ
    let q := (γ.search G nd.state all).run (threshIdx h l) W N
    (∀ z ∈ lo, 0 < u * (nd.state.rate z.1 - q.2.1 z.1) ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1) →
    A.alive b₀ l (q.1 ++ rem) ≤ ENNReal.ofReal (Real.exp (ξ * p.shift / t.budget)) *
      A.alive b₀ l (promoted u q.1 lo rem) := by
  intro u A q hlo
  have hp := γ.run_marks G nd.state all (threshIdx h l) W N hN
  have hsp := hs.spent_le (H.measurable γ.label) (H.bounds γ.label) hc hx (rem := rem) hl hp
    (fun z hz => (hlo z hz).2)
  have hS := survival_shift_le (U := U γ.label) (t := t) (lt_of_lt_of_le zero_lt_one H.budget) hsp
  have joint : A.event (q.1 ++ rem) ≤ A.event (promoted u q.1 lo rem) :=
    nd.joint_le_promoted hγ t U h all (threshIdx h l) W N u lo rem (fun z hz => (hlo z hz).1)
  exact event_mul_ofReal_le joint (Real.exp_pos _).le hS

end Percolation.Influence.Clock
