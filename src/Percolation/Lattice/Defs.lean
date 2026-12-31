/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Pi.Interval
public import Percolation.Network.Countable

/-!
# Bond percolation on `ℤ^d`: definitions

Outline: `GUIDE.md` §12.

The lattice `ℤ^d` is the Cayley network of the coordinate steps: the bond `(x, i)` joins the sites
`x` and `x + eᵢ`. All bonds are open independently with one probability `p`.

* `Lattice.network d`, `Lattice.twoPoint p x y` (`τ`, the connection probability
  `Network.connProb` of the lattice), `Lattice.percProb d p` (`θ`), `Lattice.criticalBias d`
  (`p_c`), `Lattice.armProb d p n` (`π`).
* `Lattice.supNorm`, `Lattice.oneNorm`: the norms of a site, as natural numbers;
  `Lattice.box n`, `Lattice.sphere n`: the ball and the sphere of the sup norm around `0`.
* `Lattice.decayRate p x` (`ξ`): the exponential rate of decay of `τ(0, n x)` in `n`;
  `Lattice.invCorrLength d p` (`λ`): its value on the coordinate steps;
  `Lattice.subcriticalScale d p` (`B`): the parameter `2 + 1 / p + 1 / λ` of the uniform estimates.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation

namespace Lattice

variable {d : ℕ}

/-- The sites of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The nearest-neighbour bonds of `ℤ^d`: the bond `(x, i)` joins `x` and `x + eᵢ`. -/
abbrev Bond (d : ℕ) := Site d × Fin d

/-- The coordinate step `eᵢ`. -/
def step (i : Fin d) : Site d := Pi.single i 1

/-- The nearest-neighbour lattice `ℤ^d` as a bond network. -/
def network (d : ℕ) : Network (Site d) (Bond d) := Network.cayley step

/-- The law of bond percolation on `ℤ^d` in which every bond is open with probability `p`. -/
noncomputable def law (d : ℕ) (p : unitInterval) : Measure (Bond d → Bool) :=
  bernMeasure fun _ => p

instance (p : unitInterval) : IsProbabilityMeasure (law d p) := by unfold law; infer_instance

/-- The two-point function `τ_p(x, y)`: the probability that `x` and `y` are connected. -/
noncomputable def twoPoint (p : unitInterval) (x y : Site d) : ℝ :=
  (network d).connProb (fun _ => p) x y

/-- The open cluster of the site `x`. -/
def cluster (ω : Bond d → Bool) (x : Site d) : Set (Site d) := {y | (network d).conn ω x y}

/-- The percolation probability `θ(p)`: the probability that the cluster of `0` is infinite. -/
noncomputable def percProb (d : ℕ) (p : unitInterval) : ℝ :=
  (law d p).real {ω | (cluster ω (0 : Site d)).Infinite}

/-- The critical bias `p_c(ℤ^d)`: the infimum of the biases `p` with `θ(p) > 0`. -/
noncomputable def criticalBias (d : ℕ) : unitInterval := sInf {p | 0 < percProb d p}

/-- The sup norm of a site. -/
def supNorm (x : Site d) : ℕ := Finset.univ.sup fun i => (x i).natAbs

/-- The `ℓ¹` norm of a site: the graph distance from `0`. -/
def oneNorm (x : Site d) : ℕ := ∑ i, (x i).natAbs

/-- The box `{x : ‖x‖ ≤ n}` of the sup norm. -/
def box (d n : ℕ) : Finset (Site d) := Finset.Icc (fun _ => -(n : ℤ)) fun _ => n

/-- The sphere `{x : ‖x‖ = n}` of the sup norm. -/
def sphere (d n : ℕ) : Finset (Site d) := (box d n).filter fun x => supNorm x = n

/-- The one-arm probability `π_p(n)`: the probability that `0` is connected to the sphere of
radius `n`. -/
noncomputable def armProb (d : ℕ) (p : unitInterval) (n : ℕ) : ℝ :=
  (law d p).real {ω | ∃ x ∈ sphere d n, (network d).conn ω 0 x}

/-- The rate `ξ_p(x)` of exponential decay of the two-point function in the direction `x`: the
infimum, which is also the limit, of `-ln τ_p(0, n x) / n`. For `p = 0` and `x ≠ 0` the two-point
function vanishes, and the value is `0` by the convention `ln 0 = 0`. -/
noncomputable def decayRate (p : unitInterval) (x : Site d) : ℝ :=
  ⨅ n : ℕ+, -Real.log (twoPoint p 0 ((n : ℕ) • x)) / n

/-- The inverse correlation length `λ(p)`: the rate of decay of the two-point function along the
coordinate axes. All axes have the same rate. -/
noncomputable def invCorrLength (d : ℕ) (p : unitInterval) : ℝ :=
  ⨅ i : Fin d, decayRate p (step i)

/-- The parameter `B(p) = 2 + 1 / p + 1 / λ(p)`. For `0 < p < p_c` it measures the distance of `p`
from both ends of the subcritical phase: the constants of the uniform subcritical estimates are
explicit functions of the dimension and of `B(p)`. -/
noncomputable def subcriticalScale (d : ℕ) (p : unitInterval) : ℝ :=
  2 + 1 / p + 1 / invCorrLength d p

end Lattice

end Percolation
