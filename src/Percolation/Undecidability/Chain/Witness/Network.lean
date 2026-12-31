/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Defs

/-!
# A finite path with six families of spokes

The perturbations allocate two scalar readings to each weak probe. The ratio of screen
miss probabilities is a ninth independent reading. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- Data prescribed independently of the spine and screen scales. -/
structure SpokeParams (k : ℕ) where
  /-- The spine has a nonempty set of cuts. -/
  hk : 0 < k
  /-- Four cumulative profiles on the cuts. -/
  prof : Fin 4 → Fin k → ℝ
  /-- Every cumulative mass lies between zero and one. -/
  range : ∀ i z, prof i z ∈ Set.Icc (0 : ℝ) 1
  /-- The jumps will be nonnegative spoke weights. -/
  mono : ∀ i, Monotone (prof i)
  /-- Centering leaves the orientation perturbations visible. -/
  mean : ∀ i, (∑ z : Fin k, prof i z) / (k : ℝ) = 1 / 2
  /-- Targets for the four activity and four orientation readings. -/
  u : Fin 8 → ℝ
  /-- Endpoints are allowed in all eight readings. -/
  hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1
  /-- Target ratio of screen miss probabilities. -/
  v : ℝ
  /-- The screen ratio may also be an endpoint. -/
  hv : v ∈ Set.Icc (0 : ℝ) 1

namespace Spokes

/-- Auxiliary shift function `D(u^*, kr)` for prescribing the eight boundary-inclusive scalars
`u_0, …, u_7 ∈ [0, 1]`. -/
noncomputable def witnessShiftD (uStar kr : ℝ) : ℝ :=
  if uStar < 1 then Real.sqrt kr * Real.sqrt (uStar / (1 - uStar))
  else kr ^ (1 / 4 : ℝ)

/-- Spoke-path bond network on `Fin (k + 1) ⊕ Fin 6`: `k` spine edges `(z, z + 1)` and
`6 * (k + 1)` spoke edges `(probe p, vertex w)`. -/
def spokePathNetwork (k : ℕ) : Network (Fin (k + 1) ⊕ Fin 6) (Fin k ⊕ (Fin 6 × Fin (k + 1))) where
  members
    | .inl z => {.inl z.castSucc, .inl z.succ}
    | .inr (p, w) => {.inr p, .inl w}

/-- Terminal embedding `Fin 8 → Fin (k + 1) ⊕ Fin 6` sending `0 ↦ 0`, `1 ↦ k`, `2 + i ↦ probe i`. -/
def spokePathTerm (k : ℕ) (x : Fin 8) : Fin (k + 1) ⊕ Fin 6 :=
  match terminalEquiv.symm x with
  | .inl false => .inl 0
  | .inl true => .inl (Fin.last k)
  | .inr i => .inr i

/-- Every edge of `spokePathNetwork k` has at most two endpoints, so it is a bond network. -/
theorem isBond_spokePathNetwork (k : ℕ) : (spokePathNetwork k).IsBond := by
  rintro (z | ⟨p, w⟩) <;> simp [spokePathNetwork, Finset.card_le_two]

/-- Vertex weights `m_i(w)` for weak probe `i` in the path-with-spokes witness. -/
noncomputable def witnessSpokeWeight (k : ℕ) (η : ℝ) (p : Fin k → ℝ) (w : Fin (k + 1)) : ℝ :=
  let xt : Fin k → ℝ := fun z => (1 - 2 * η) * p z + 2 * η
  if w.val = 0 then
    if hk : 0 < k then xt ⟨0, hk⟩ else 1
  else if hwk : w.val < k then
    xt ⟨w.val, hwk⟩ - xt ⟨w.val - 1, by omega⟩
  else
    if hk : 0 < k then 1 - xt ⟨k - 1, by omega⟩ else 0

/-- Screen miss probability `q_{sc}(w)` at vertex `w`. -/
def witnessScreenMiss {k : ℕ} (q vStar : ℝ) (sc : Fin 2) (w : Fin (k + 1)) : ℝ :=
  if w.val = 0 then
    if sc = 0 then q * (vStar + (1 - vStar) * q) else q * (1 - vStar + vStar * q)
  else q

/-- The four weak probes have small independent spokes. The two screens miss an
ordinary junction with probability `q`; the first junction adjusts their ratio. -/
noncomputable def spokeOnlyBias {k : ℕ} (r q : ℝ) (cfg : SpokeParams k) :
    Fin 6 × Fin (k + 1) → ℝ := fun (p, w) =>
  if h : p.val < 4 then
    let i : Fin 4 := ⟨p.val, h⟩
    (k * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) (k * r)) *
      witnessSpokeWeight k (witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) (k * r)) (cfg.prof i) w
  else 1 - witnessScreenMiss q cfg.v ⟨p.val - 4, by omega⟩ w

/-- The spine edges all have the same closing probability `r`. -/
noncomputable def spokePathBias {k : ℕ} (r q : ℝ) (cfg : SpokeParams k) :
    Fin k ⊕ (Fin 6 × Fin (k + 1)) → ℝ :=
  Sum.elim (fun _ => 1 - r) (spokeOnlyBias r q cfg)

/-- Partition law of the independent spine and spokes. -/
noncomputable def spokePathLaw {k : ℕ} (r q : ℝ) (cfg : SpokeParams k) : Setoid (Fin 8) → ℝ :=
  (spokePathNetwork k).termLaw (spokePathTerm k) (spokePathBias r q cfg)

/-- The weak bias is the activity scale times a jump of the shifted profile. -/
theorem spokeOnlyBias_weak_eq {k : ℕ} (r q : ℝ) (cfg : SpokeParams k) (i : Fin 4)
    (w : Fin (k + 1)) :
    spokeOnlyBias r q cfg (weakProbe i, w) =
      (k * r) ^ 4 * (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) (k * r)) *
        witnessSpokeWeight k (witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) (k * r))
          (cfg.prof i) w := by
  simp only [spokeOnlyBias, weakProbe, i.isLt, ↓reduceDIte]

/-- The screen bias gives the prescribed miss probability. -/
theorem spokeOnlyBias_screen_eq {k : ℕ} (r q : ℝ) (cfg : SpokeParams k) (sc : Fin 2)
    (w : Fin (k + 1)) :
    1 - spokeOnlyBias r q cfg (screenProbe sc, w) = witnessScreenMiss q cfg.v sc w := by
  simp [spokeOnlyBias, screenProbe]

/-- The affine perturbation of the profile for orientation calibration. -/
noncomputable def witnessShiftProf {k : ℕ} (r : ℝ) (cfg : SpokeParams k) (i : Fin 4)
    (z : Fin k) : ℝ :=
  let η := witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) (k * r)
  (1 - 2 * η) * cfg.prof i z + 2 * η

/-- The full family of edge biases is admissible whenever its two parts are. -/
theorem spokePathBias_isBias {k : ℕ} {r q : ℝ} {cfg : SpokeParams k}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1) :
    IsBias (spokePathBias r q cfg) := by
  rintro (z | ⟨p, w⟩)
  · exact ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩
  · exact ⟨(hp p w).1, (hp p w).2.le⟩

end Spokes

end Percolation.BondChain
