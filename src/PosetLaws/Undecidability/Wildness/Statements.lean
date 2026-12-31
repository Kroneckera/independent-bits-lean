/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Wildness.Setting
public import ComputableAnalysis.Computability.Oracle.Prefix
public import ComputableAnalysis.Computability.Real.ContinuousOn
public import ComputableAnalysis.Computability.Real.Name
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements of the fixed-quadratic readers

Statements of the fixed-quadratic readers: one fixed rational quadratic on the laws of a Boolean
cube whose dilated excess has exactly the effectively open subsets of `[0,1]` as positive loci,
approximates every computable continuous ratio on them, and reads every partial computable
function at two caps and at one cap (GUIDE.md §11).

The objects of the setting are in `Wildness/Setting.lean`. The notions of computable analysis
are those of the library `ComputableAnalysis`: a name of `O ⊆ [0,1]` is a code `c` enumerating
rational open intervals with `O = [0,1] ∩ ⋃ₙ Iₙ` (`IsUnitOpenName`, `EffectivelyOpenUnit`); a
certified interval is a rational `J ⊆ [0,1]` with a finite list of indices whose intervals cover
it; `r` is computable continuous for a name when a code outputs, from a certified interval and
`k`, a rational polygon within `2^(-k)` of `r` on `J` (`IsComputableContinuousFor`); Cauchy
names are `|q n - x| ≤ 2^(-n)` (`Real.IsCauchyName`); a type-2 algorithm is a computable total
prefix machine run by `evalPrefix` (the answer on the first answering prefix). Algorithms that
take algorithms are computable maps on `Nat.Partrec.Code`.

Statements:
* `FixedQuadraticReaderFiftyFive`: `IsFixedQuadraticReader 55 2^(-42) 131076 f c` for some
  rational quadratic `f` on `B_55` and `c > 0`.
* `FixedQuadraticReader`: the same with `m = d + 15`, `τ = 2^(-d-2)` for some `d`.
* `DilatedExcessReading`: statements 0 and 3 at two caps, for one quadratic on `B_(d+15)`.

`IsFixedQuadraticReader m τ M f c` collects, for one objective `f` and one rational `c`:
degree at most two, `c > 0`, `A_f(0) = 0`, the remark "unchanged with suprema over `F_m`"
(`capSup_eq`, at every cap `δ ≥ 0`), statements 0, 1, 2 and its converse, 3 (two caps and one
cap, with one offset `r₀`) and the decoder.

**The "single algorithm" sentence of statement 3.** Read literally ("given `(i, n)` and access
to approximations of `D(δ_j)`, halts exactly when `Φ(i, n)` is defined and outputs it") it is
vacuous: such an algorithm may ignore the approximations and run `φ_i(n)`. It is replaced by
the explicit decoding formula (`OneCapReading`: `Y` within `1/4` of `Θ` and
`k = v₂(Y)/(2M-1) - 2j - 1`) together with `OneCapDecoder`: one type-2 algorithm that reads only
`j` and a Cauchy name of a real `x`, and on every `x` of the promise set (`x > 0` with `Θ`
within `1/4` of an integer, or `x ≤ 0`) halts exactly when `x > 0`, with output
`v₂(Y)/(2M-1) - 2j - 1`. Since it must work for all such `x`, it cannot consult `Φ`. At
`x = D(δ_j)` the promise holds (statement 3), so the literal sentence follows.
-/

@[expose] public section

namespace PosetLaws.Undecidability.Wildness

open Set Filter Asymptotics Nat.Partrec
open scoped Topology

/-! ### Statements 0–3 for an excess function `D` and a cap `τ` -/

/-- Statement 0, **baseline and flatness**: `D ≥ 0` on `[0, τ]`; `D(δ) ≤ K 2^(-τ/δ)` on `(0, τ]`
for some `K`; `D(δ) = o(δ^k)` as `δ → 0⁺` for every `k`; and `D(q_e(y)) > 0` exactly when
`D(2 q_e(y)) > 0`, for every `e` and `y ∈ [0,1]`. -/
def BaselineFlat (D : ℝ → ℝ) (τ : ℝ) : Prop :=
  (∀ δ ∈ Icc 0 τ, 0 ≤ D δ) ∧
    (∃ K : ℝ, ∀ δ ∈ Ioc 0 τ, D δ ≤ K * (2 : ℝ) ^ (-τ / δ)) ∧
    (∀ k : ℕ, D =o[𝓝[>] 0] fun δ => δ ^ k) ∧
    ∀ (e : ℕ), ∀ y ∈ Icc (0 : ℝ) 1, 0 < D (sampleCap τ e y) ↔ 0 < D (2 * sampleCap τ e y)

/-- Statement 1, **positive loci**: the domains `dom R_e` are exactly the effectively open subsets
of `[0,1]`; a name of `dom R_e` is computable from `e`; an `e` with `dom R_e = O` is computable
from a name of `O`. -/
def PositiveLoci (D : ℝ → ℝ) (τ : ℝ) : Prop :=
  (∀ O : Set ℝ, EffectivelyOpenUnit O ↔ ∃ e, capRatioDom D τ e = O) ∧
    (∃ g : ℕ → Code, Computable g ∧ ∀ e, IsUnitOpenName (g e) (capRatioDom D τ e)) ∧
    ∃ h : Code → ℕ, Computable h ∧ ∀ c O, IsUnitOpenName c O → capRatioDom D τ (h c) = O

/-- Statement 2, **approximation**: one algorithm, given a name `cO` of `O` and codes `cr`, `cε`
showing that `r, ε : O → (0, ∞)` are computable continuous for it, outputs `e` with
`dom R_e = O` and `|R_e(y) - r(y)| < ε(y)` on `O`. -/
def Approximation (D : ℝ → ℝ) (τ : ℝ) : Prop :=
  ∃ A : Code × Code × Code → ℕ, Computable A ∧
    ∀ (cO cr cε : Code) (O : Set ℝ) (r ε : ℝ → ℝ), IsUnitOpenName cO O →
      (∀ y ∈ O, 0 < r y) → (∀ y ∈ O, 0 < ε y) →
      IsComputableContinuousFor cO cr r → IsComputableContinuousFor cO cε ε →
      capRatioDom D τ (A (cO, cr, cε)) = O ∧
        ∀ y ∈ O, |capRatio D τ (A (cO, cr, cε)) y - r y| < ε y

/-- Statement 2, **the converse**: if `O ⊆ [0,1]`, `r` and a computable sequence `(e_k)` satisfy
`dom R_{e_k} = O` and `|R_{e_k} - r| < 2^(-k)` on `O` for every `k`, then `O` is effectively open
and `r` is computable continuous for every name of `O`. -/
def ApproximationConverse (D : ℝ → ℝ) (τ : ℝ) : Prop :=
  ∀ (O : Set ℝ) (r : ℝ → ℝ) (e : ℕ → ℕ), O ⊆ Icc 0 1 → Computable e →
    (∀ k, capRatioDom D τ (e k) = O) →
    (∀ k, ∀ y ∈ O, |capRatio D τ (e k) y - r y| < ((2 : ℝ) ^ k)⁻¹) →
    EffectivelyOpenUnit O ∧ ∀ cO, IsUnitOpenName cO O → ∃ cr, IsComputableContinuousFor cO cr r

/-- Statement 3, **reading at two caps**, at the offset `r₀`: with `j = ⟨i, n, r₀⟩` and
`δ_j = τ 2^(-6j-3)`, if `Φ(i, n)` is undefined then `D(δ_j) = D(2δ_j) = 0`; if `Φ(i, n) = k` then
both are positive and `|D(2δ_j)/D(δ_j) - (1 + k)| < 1/4`. -/
def TwoCapReading (D : ℝ → ℝ) (τ : ℝ) (r₀ : ℕ) : Prop :=
  ∀ i n : ℕ,
    (¬(phi i n).Dom →
        D (readCap τ (readAddress r₀ i n)) = 0 ∧ D (2 * readCap τ (readAddress r₀ i n)) = 0) ∧
      ∀ k ∈ phi i n,
        0 < D (readCap τ (readAddress r₀ i n)) ∧ 0 < D (2 * readCap τ (readAddress r₀ i n)) ∧
          |D (2 * readCap τ (readAddress r₀ i n)) / D (readCap τ (readAddress r₀ i n)) - (1 + k)|
            < 1 / 4

/-- Statement 3, **reading at one cap**, at the offset `r₀`: if `Φ(i, n) = k` then the integer `Y`
nearest to `Θ = (c / D(δ_j))^(1/(4M))` satisfies `|Θ - Y| < 1/4` and
`k = v₂(Y)/(2M - 1) - 2j - 1`. -/
def OneCapReading (D : ℝ → ℝ) (τ : ℝ) (M : ℕ) (c : ℚ) (r₀ : ℕ) : Prop :=
  ∀ i n : ℕ, ∀ k ∈ phi i n,
    |oneCapTheta M c (D (readCap τ (readAddress r₀ i n))) -
        round (oneCapTheta M c (D (readCap τ (readAddress r₀ i n))))| < 1 / 4 ∧
      oneCapValue M c (readAddress r₀ i n) (D (readCap τ (readAddress r₀ i n))) = k

/-- **The decoder** of statement 3, a type-2 algorithm: from an address `j` and the prefixes of a
Cauchy name of a real `x`, it halts exactly when `x > 0` and then outputs
`v₂(Y)/(2M - 1) - 2j - 1`, `Y` the integer nearest to `Θ = (c / x)^(1/(4M))`, for every `x` with
the promise that `Θ` is within `1/4` of an integer when `x > 0`. -/
def OneCapDecoder (M : ℕ) (c : ℚ) : Prop :=
  ∃ dec : ℕ → List ℚ → Option ℚ, Computable₂ dec ∧
    ∀ (j : ℕ) (x : ℝ) (φ : ℕ → ℚ), Real.IsCauchyName φ x →
      (0 < x → |oneCapTheta M c x - round (oneCapTheta M c x)| < 1 / 4) →
      ((evalPrefix dec φ j).Dom ↔ 0 < x) ∧ ∀ q ∈ evalPrefix dec φ j, q = oneCapValue M c j x

/-- The statements of the fixed-quadratic reader for one objective `f` on `B_m`, one cap `τ`, the
exponent `M` and one rational `c`: `f` is quadratic, `c > 0`, `A_f(0) = 0`, the suprema over
`F_m` equal the maxima over `U_m` at every cap `δ ≥ 0`, and statements 0, 1, 2 (with its
converse) and 3 (two caps and one cap, at one offset `r₀`) hold for the excess `D` of `f`, with
the decoder of statement 3. -/
structure IsFixedQuadraticReader (m : ℕ) (τ : ℝ) (M : ℕ) (f : MvPolynomial (Cube m) ℚ) (c : ℚ) :
    Prop where
  totalDegree_le : f.totalDegree ≤ 2
  pos : 0 < c
  capMax_zero : capMax (fun μ => MvPolynomial.aeval μ f) 0 = 0
  capSup_eq : ∀ δ : ℝ, 0 ≤ δ →
    capSup (fun μ => MvPolynomial.aeval μ f) δ = capMax (fun μ => MvPolynomial.aeval μ f) δ
  baseline : BaselineFlat (capExcess f) τ
  loci : PositiveLoci (capExcess f) τ
  approx : Approximation (capExcess f) τ
  converse : ApproximationConverse (capExcess f) τ
  reading : ∃ r₀ : ℕ, TwoCapReading (capExcess f) τ r₀ ∧ OneCapReading (capExcess f) τ M c r₀
  decoder : OneCapDecoder M c

end PosetLaws.Undecidability.Wildness

/-! ### The main statements -/

namespace PosetLaws.Undecidability

open Wildness

/-- **One fixed quadratic on 55 output bits reads all effectively open sets and all partial
computable functions**: with `m = 55`,
`τ = 2^(-42)` and `M = 131076` there are a rational quadratic `f` in the atom masses of `B_55`
and a rational `c > 0` satisfying statements 0–3. -/
def FixedQuadraticReaderFiftyFive : Prop :=
  ∃ (f : MvPolynomial (Cube 55) ℚ) (c : ℚ),
    IsFixedQuadraticReader 55 ((2 : ℝ) ^ (-42 : ℤ)) 131076 f c

/-- **One fixed quadratic reads all effectively open sets and all partial computable functions**:
for some `d`, with `m = d + 15`,
`τ = 2^(-d-2)` and `M = 131076`, there are a rational quadratic `f` in the atom masses of `B_m`
and a rational `c > 0` satisfying statements 0–3. -/
def FixedQuadraticReader : Prop :=
  ∃ (d : ℕ) (f : MvPolynomial (Cube (d + 15)) ℚ) (c : ℚ),
    IsFixedQuadraticReader (d + 15) ((2 : ℝ) ^ (-(d + 2 : ℤ))) 131076 f c

/-- **The dilated excess of one fixed quadratic reads all partial computable functions**
(statements 0 and 3; statements 1 and 2 are part of `FixedQuadraticReader`): for some `d`, with
`m = d + 15` and `τ = 2^(-d-2)`, there is a rational quadratic `f` in the atom masses of `B_m` with
`A_f(0) = 0`, the suprema over `F_m` equal to the maxima at every cap, the baseline and flatness of
statement 0 and the reading at two caps. -/
def DilatedExcessReading : Prop :=
  ∃ (d : ℕ) (f : MvPolynomial (Cube (d + 15)) ℚ),
    f.totalDegree ≤ 2 ∧ capMax (fun μ => MvPolynomial.aeval μ f) 0 = 0 ∧
      (∀ δ : ℝ, 0 ≤ δ →
        capSup (fun μ => MvPolynomial.aeval μ f) δ = capMax (fun μ => MvPolynomial.aeval μ f) δ) ∧
      BaselineFlat (capExcess f) ((2 : ℝ) ^ (-(d + 2 : ℤ))) ∧
      ∃ r₀ : ℕ, TwoCapReading (capExcess f) ((2 : ℝ) ^ (-(d + 2 : ℤ))) r₀

end PosetLaws.Undecidability
