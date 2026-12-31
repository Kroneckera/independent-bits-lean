/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteStars.Defs
public import Percolation.Undecidability.Ruler.Tests

/-!
# Terminal labels, scalar indices and scale bounds

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset
open Percolation.SiteRuler Percolation.SiteStars

namespace Percolation.SiteMain

/-! ### Symbolic size constants -/

/-- Number of core ruler terminals (`18 * 4 + 2 = 74`). -/
def siteMainCoreCount : ℕ := 74

/-- Number of Lagrange interpolation layers (`55`). -/
def siteMainLayers : ℕ := 55

/-- Number of arms in the two selectable stars (`55 * 18 * 5 = 4950`). -/
def siteMainArms : ℕ := 4950

/-- Number of explicit cut assignments (`1036`). -/
def siteMainAssigns : ℕ := 1036

/-- Number of listed subsets per star root (`1 + 55 * 1036 = 56981`). -/
def siteMainTagsPerSide : ℕ := 1 + siteMainLayers * siteMainAssigns

/-- Number of fresh star terminals (`4 + 9 * 4950 + 2 * 113962 = 272478`). -/
def siteMainStarSlots : ℕ :=
  4 + 9 * siteMainArms + 2 * (siteMainTagsPerSide + siteMainTagsPerSide)

/-- Starting index for the scalar root and leaves (`74 + 272478 = 272552`). -/
def scalarBase : ℕ := siteMainCoreCount + siteMainStarSlots

/-- Number of auxiliary scalar leaves (`3113`, indices `0 .. 3112`). -/
def siteMainScalarLeaves : ℕ := 3113

/-- Total fixed terminal overhead (`276000`), accommodating all core, star, and scalar terminals. -/
def siteMainOverhead : ℕ := 276000

/-- Ambient size parameter `N = 2 ^ 20` passed to `StarParams`. -/
def siteMainStarN : ℕ := 2 ^ 20

/-- Weight exponent `M = 2 ^ 28`. -/
def siteMainM : ℕ := 2 ^ 28

/-- The root and all allocated scalar leaves fit in the fixed overhead. -/
theorem scalarBase_add_leaves_lt_overhead :
    scalarBase + 1 + siteMainScalarLeaves ≤ siteMainOverhead := by
  unfold scalarBase siteMainCoreCount siteMainStarSlots siteMainArms siteMainTagsPerSide
    siteMainLayers siteMainAssigns siteMainScalarLeaves siteMainOverhead
  omega

/-! ### Core ruler, star, scalar, and output terminal indices in `ℕ` -/

/-- Core mark `B_x` (`0 .. 17`). -/
def coreB (x : Port18) : ℕ := (port18Equiv x).val

/-- Core socket `A_x` (`18 .. 35`). -/
def coreA (x : Port18) : ℕ := 18 + (port18Equiv x).val

/-- Core witness `C_x` (`36 .. 53`). -/
def coreC (x : Port18) : ℕ := 36 + (port18Equiv x).val

/-- Core monitor `z_x` (`54 .. 71`). -/
def coreZ (x : Port18) : ℕ := 54 + (port18Equiv x).val

/-- Core common switch mark `U` (`72`). -/
def coreU : ℕ := 72

/-- Core common switch monitor `w` (`73`). -/
def coreW : ℕ := 73

/-- Upper bound on the labels of `coreB`. -/
theorem coreB_lt (x : Port18) : coreB x < 18 := (port18Equiv x).isLt

/-- Upper bound on the labels of `coreA`. -/
theorem coreA_lt (x : Port18) : coreA x < 36 := by have := (port18Equiv x).isLt; unfold coreA; omega

/-- Upper bound on the labels of `coreC`. -/
theorem coreC_lt (x : Port18) : coreC x < 54 := by have := (port18Equiv x).isLt; unfold coreC; omega

/-- Upper bound on the labels of `coreZ`. -/
theorem coreZ_lt (x : Port18) : coreZ x < 72 := by have := (port18Equiv x).isLt; unfold coreZ; omega

/-- Computable injection of the `272478` fresh star slots into `[74, 272552)`. -/
def starSlotIdx : StarSlot siteMainArms siteMainTagsPerSide siteMainTagsPerSide → ℕ
  | .rootC => 74
  | .rootD => 75
  | .switchU => 76
  | .switchW => 77
  | .mid j => 78 + j.val
  | .markM j => 78 + siteMainArms + j.val
  | .sockM j => 78 + 2 * siteMainArms + j.val
  | .witM j => 78 + 3 * siteMainArms + j.val
  | .monM j => 78 + 4 * siteMainArms + j.val
  | .markH j => 78 + 5 * siteMainArms + j.val
  | .sockH j => 78 + 6 * siteMainArms + j.val
  | .witH j => 78 + 7 * siteMainArms + j.val
  | .monH j => 78 + 8 * siteMainArms + j.val
  | .tagL a => 78 + 9 * siteMainArms + a.val
  | .monL a => 78 + 9 * siteMainArms + siteMainTagsPerSide + a.val
  | .tagR b => 78 + 9 * siteMainArms + 2 * siteMainTagsPerSide + b.val
  | .monR b => 78 + 9 * siteMainArms + 3 * siteMainTagsPerSide + b.val

/-- Each star slot follows all core terminals. -/
theorem siteMainCoreCount_le_starSlotIdx
    (s : StarSlot siteMainArms siteMainTagsPerSide siteMainTagsPerSide) :
    siteMainCoreCount ≤ starSlotIdx s := by
  cases s <;> dsimp [starSlotIdx, siteMainCoreCount] <;> omega

/-- Every star slot precedes the scalar root. -/
theorem starSlotIdx_lt_scalarBase
    (s : StarSlot siteMainArms siteMainTagsPerSide siteMainTagsPerSide) :
    starSlotIdx s < scalarBase := by
  cases s with
  | rootC | rootD | switchU | switchW =>
    dsimp [starSlotIdx, scalarBase, siteMainCoreCount, siteMainStarSlots, siteMainArms,
      siteMainTagsPerSide, siteMainLayers, siteMainAssigns]
    omega
  | mid j | markM j | sockM j | witM j | monM j | markH j | sockH j | witH j | monH j =>
    have hj := j.isLt
    dsimp [starSlotIdx, scalarBase, siteMainCoreCount, siteMainStarSlots]
    omega
  | tagL a | monL a | tagR a | monR a =>
    have ha := a.isLt
    dsimp [starSlotIdx, scalarBase, siteMainCoreCount, siteMainStarSlots]
    omega

-- Recover the block number and the position within a block of width `m`.
private def readSlotBlock {m : ℕ} (hm : 0 < m) (base i : ℕ) : ℕ × Fin m :=
  ((i - base) / m, ⟨(i - base) % m, Nat.mod_lt _ hm⟩)

private lemma readSlotBlock_add {m : ℕ} (hm : 0 < m) (base k : ℕ) (j : Fin m) :
    readSlotBlock hm base (base + k * m + j.val) = (k, j) := by
  refine Prod.ext ?_ (Fin.ext ?_) <;> dsimp only [readSlotBlock]
  all_goals rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm (k * m)]
  · rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

private def readStarSlot (i : ℕ) : StarSlot siteMainArms siteMainTagsPerSide siteMainTagsPerSide :=
  if i < 78 then
    match i with
    | 74 => .rootC
    | 75 => .rootD
    | 76 => .switchU
    | _ => .switchW
  else if i < 78 + 9 * siteMainArms then
    have hm : 0 < siteMainArms := by unfold siteMainArms; omega
    match readSlotBlock hm 78 i with
    | (0, j) => .mid j
    | (1, j) => .markM j
    | (2, j) => .sockM j
    | (3, j) => .witM j
    | (4, j) => .monM j
    | (5, j) => .markH j
    | (6, j) => .sockH j
    | (7, j) => .witH j
    | (_, j) => .monH j
  else
    have hm : 0 < siteMainTagsPerSide := by unfold siteMainTagsPerSide; omega
    match readSlotBlock hm (78 + 9 * siteMainArms) i with
    | (0, j) => .tagL j
    | (1, j) => .monL j
    | (2, j) => .tagR j
    | (_, j) => .monR j

/-- Distinct star slots have distinct terminal labels. -/
theorem starSlotIdx_injective :
    Function.Injective starSlotIdx := by
  suffices Function.LeftInverse readStarSlot starSlotIdx from this.injective
  have first {m : ℕ} (hm : 0 < m) (base : ℕ) (j : Fin m) :
      readSlotBlock hm base (base + j.val) = (0, j) := by
    simpa only [Nat.zero_mul, Nat.add_zero] using readSlotBlock_add hm base 0 j
  have second {m : ℕ} (hm : 0 < m) (base : ℕ) (j : Fin m) :
      readSlotBlock hm base (base + m + j.val) = (1, j) := by
    simpa only [Nat.one_mul] using readSlotBlock_add hm base 1 j
  intro s
  cases s <;> rw [starSlotIdx] <;> unfold readStarSlot
  case rootC | rootD | switchU | switchW => rfl
  all_goals rw [ite_eq_right (by omega)]
  case' mid | markM | sockM | witM | monM | markH | sockH | witH | monH =>
    rw [ite_eq_left (by omega)]
  case' tagL | monL | tagR | monR => rw [ite_eq_right (by omega)]
  all_goals simp only [first, second, readSlotBlock_add]

/-- Common root terminal for all scalar leaf edges (`272552`). -/
def scalarRoot : ℕ := scalarBase

/-- Auxiliary scalar leaf terminal `k` (`0 ≤ k < 3113`, index `272553 + k < 276000`). -/
def scalarLeaf (k : ℕ) : ℕ := scalarBase + 1 + k

/-- Every allocated scalar leaf lies below the output labels. -/
theorem scalarLeaf_lt_overhead {k : ℕ} (hk : k < siteMainScalarLeaves) :
    scalarLeaf k < siteMainOverhead := by
  have := scalarBase_add_leaves_lt_overhead
  unfold scalarLeaf; omega

/-- Output terminal `z_i` for Diophantine unknown `i` (`276000 + i`). -/
def outLabel (i : ℕ) : ℕ := siteMainOverhead + i

/-- The output corresponding to an input variable fits in the ambient terminal set. -/
theorem outLabel_lt {b n i : ℕ} (hi : i < b) (hn : b + siteMainOverhead ≤ n) :
    outLabel i < n := by
  unfold outLabel; omega

/-! ### Named Binary-DAG scalar-leaf indices (`0 .. 2017 < 3113`) -/

/-- Total number of scalar leaves actually allocated (`2018 ≤ 3113`). -/
def siteMainUsedScalars : ℕ := 2018

/-- Free scalar `s` (`1 / k` in the clean construction). -/
def idxS : ℕ := 0
/-- Free scalar `x` (arbitrarily small in the clean construction). -/
def idxX : ℕ := 1
/-- `u₀ = s x / (2 H)` (gate `2 H * u₀ - s * x = 0`). -/
def idxU0 : ℕ := 2
/-- `u_g = u₀ ^ g`. -/
def idxUg : ℕ := 3
/-- Successive squares `sq_i = u_g ^ (2 ^ (i + 1))` for `0 ≤ i < 22`; `i = 21` is `a`. -/
def idxSq (i : ℕ) : ℕ := 4 + i
/-- Scale parameter `a = sq_21` (`idx = 25`). -/
def idxA : ℕ := idxSq 21
/-- Guard rate `t = a ^ 2` (`idx = 26`). -/
def idxT : ℕ := 26
/-- Unknown step `h_* = t * s` (`idx = 27`). -/
def idxHstar : ℕ := 27
/-- Power `t ^ g` (`idx = 28`). -/
def idxTg : ℕ := 28
/-- Power `s ^ j` for `1 ≤ j ≤ 17` (`j = 1` reuses `idxS`; `2 ≤ j ≤ 17` at `29 .. 44`). -/
def idxSPow (j : ℕ) : ℕ := if j ≤ 1 then idxS else 29 + (j - 2)
/-- Binary power `a ^ (2 ^ k)` for `0 ≤ k ≤ 28`: `k = 0` is `idxA`, `k = 1` is `idxT`,
`2 ≤ k ≤ 28` live at `45 .. 71` (`k = 28` is `a ^ M` at `71`). -/
def idxAPow2 (k : ℕ) : ℕ := if k = 0 then idxA else if k = 1 then idxT else 45 + (k - 2)
/-- Master positive weight `w = t ^ g * a ^ M = a ^ (M + 2 g)` (`idx = 72`). -/
def idxW : ℕ := 72

/-- The `14` symbolic `a`-exponents (`< 2 ^ 28 = siteMainM`) assembled by binary powering. -/
def aTargetExp : Fin 14 → ℕ
  | ⟨0, _⟩ => 640                    -- `σ_core`
  | ⟨1, _⟩ => 2000                   -- `r`
  | ⟨2, _⟩ => 4000                   -- `r ^ 2`
  | ⟨3, _⟩ => 4000000                -- `q_star = ε ^ 10`
  | ⟨4, _⟩ => 24000000               -- `σ_star = ε ^ 60`
  | ⟨5, _⟩ => siteMainM - 1          -- `a ^ (M - 1)` (arithmetic row & `e = 1`)
  | ⟨6, _⟩ => siteMainM - 3          -- `e = 3`
  | ⟨7, _⟩ => siteMainM - 480        -- `e = 480`
  | ⟨8, _⟩ => siteMainM - 750        -- `e = 750`
  | ⟨9, _⟩ => siteMainM - 1200       -- `e = 1200`
  | ⟨10, _⟩ => siteMainM - 2400000   -- `e = 2400000` (`ε ^ 6`)
  | ⟨11, _⟩ => siteMainM - 16000000  -- `e = 16000000` (`ε ^ 40`)
  | ⟨12, _⟩ => siteMainM - 48000000  -- `e = 48000000` (`ε ^ 120`)
  | ⟨13, _⟩ => siteMainM - 216037    -- base cut scale `a ^ (M - 216037)`

/-- Every prescribed exponent of the ruler scale fits in 28 bits. -/
theorem aTargetExp_lt (which : Fin 14) : aTargetExp which < 2 ^ 28 := by
  have hpow : 0 < 2 ^ 28 := Nat.pow_pos (by omega)
  have h25 : 2 ^ 25 ≤ 2 ^ 28 := Nat.pow_le_pow_right (by omega) (by omega)
  match which with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ =>
    dsimp only [aTargetExp]
    exact lt_of_lt_of_le (by norm_num : _ < 2 ^ 25) h25
  | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ | ⟨11, _⟩ | ⟨12, _⟩ | ⟨13, _⟩ =>
    dsimp only [aTargetExp, siteMainM]
    exact Nat.sub_lt hpow (by omega)

/-- Binary-assembly step `(which, bit)` for `a ^ (aTargetExp which)` (`73 .. 464`). -/
def idxAExpStep (which bit : ℕ) : ℕ := 73 + which * 28 + bit
/-- Completed assembled power `a ^ (aTargetExp which)` (`bit = 27`). -/
def idxAExp (which : ℕ) : ℕ := idxAExpStep which 27

/-- Core switch rate `q_core = a ^ 128` (reuses `a ^ (2 ^ 7)`). -/
def idxQCore : ℕ := idxAPow2 7
/-- Core monitor rate `σ_core = a ^ 640`. -/
def idxSigCore : ℕ := idxAExp 0
/-- Star base rate `r = a ^ 2000`. -/
def idxR : ℕ := idxAExp 1
/-- Star squared rate `r ^ 2 = a ^ 4000`. -/
def idxRSq : ℕ := idxAExp 2
/-- Star switch rate `q_star = ε ^ 10 = a ^ 4000000`. -/
def idxQStar : ℕ := idxAExp 3
/-- Star monitor rate `σ_star = ε ^ 60 = a ^ 24000000`. -/
def idxSigStar : ℕ := idxAExp 4
/-- Arithmetic row weight `a ^ (M - 1)`. -/
def idxAMMinus1 : ℕ := idxAExp 5

/-- Scaled tolerance weights `t ^ g * a ^ (M - e)` (`465 .. 472`) for the `8` non-arithmetic
exponents `e ∈ {1, 3, 480, 750, 1200, 2400000, 16000000, 48000000}`. -/
def idxScaleE (i : ℕ) : ℕ := 465 + i
/-- Pre-multiplied star alternating-sum weight `scaleE 6 * q_star` (`idx = 473`). -/
def idxScaleQStar : ℕ := 473
/-- Cut-scale ladder `t ^ g * a ^ (M - 216037 + d)` for `0 ≤ d ≤ 36` (`474 .. 510`). -/
def idxCutScale (d : ℕ) : ℕ := 474 + d
/-- `(1 - t) ^ (k + 1)` for `0 ≤ k < 16` (`511 .. 526`). -/
def idxOneMinusTPow (k : ℕ) : ℕ := 511 + k
/-- `(1 - t) * cutScale d` for `d ∈ {22, 10, 8}` (`527 .. 529`). -/
def idxCutScaleOMT (which : ℕ) : ℕ := 527 + which
/-- `(1 - r) ^ (k + 1)` for `0 ≤ k < 36` (`530 .. 565`). -/
def idxOneMinusRPow (k : ℕ) : ℕ := 530 + k
/-- Binary powers `(1 - r) ^ (2 ^ k)` (`k = 0` reuses `idxOneMinusRPow 0`; `1 ≤ k ≤ 12` at
`566 .. 577`). -/
def idxOneMinusRPow2 (k : ℕ) : ℕ := if k = 0 then idxOneMinusRPow 0 else 566 + (k - 1)

/-- The `3` symbolic `(1 - r)` exponents (`< 2 ^ 13 = 8192`): `1944`, `2934`, `4950`. -/
def omrTargetExp : Fin 3 → ℕ
  | ⟨0, _⟩ => 1944
  | ⟨1, _⟩ => 2934
  | ⟨2, _⟩ => 4950

/-- Every prescribed exponent of the closed-arm rate fits in 13 bits. -/
theorem omrTargetExp_lt (which : Fin 3) : omrTargetExp which < 2 ^ 13 := by
  fin_cases which <;> decide

/-- Binary-assembly step `(which, bit)` for `(1 - r) ^ (omrTargetExp which)` (`578 .. 616`). -/
def idxOMRExpStep (which bit : ℕ) : ℕ := 578 + which * 13 + bit
/-- Completed assembled power `(1 - r) ^ (omrTargetExp which)` (`bit = 12`). -/
def idxOMRExp (which : ℕ) : ℕ := idxOMRExpStep which 12
/-- `(1 - r) ^ (2934 + k)` for `0 ≤ k ≤ 36` (`617 .. 653`). -/
def idxOMRL (k : ℕ) : ℕ := 617 + k
/-- `(1 - r) ^ (1944 + k)` for `0 ≤ k ≤ 36` (`654 .. 690`). -/
def idxOMRR (k : ℕ) : ℕ := 654 + k
/-- `scaleE 0 * (1 - r) ^ 4950` (`idx = 691`, also `e = 1, l = 0` RHS base). -/
def idxRhsLinear : ℕ := 691
/-- `scaleE 1 * (1 - r) ^ 4950` (`idx = 692`). -/
def idxRhsCubic : ℕ := 692
/-- Cut RHS base weights (`693 .. 697`): `0: (e=3,l=16)`, `1: (e=1,l=12)`, `2: (e=1,l=6)`,
`3: (e=3,l=6)`, `4: t * (e=3,l=6)`. -/
def idxRHSBase (which : ℕ) : ℕ := 693 + which
/-- Star layer shift `c_j = v_j (1 - 2 v_j)` (`698 .. 752`). -/
def idxLayerC (j : ℕ) : ℕ := 698 + j
/-- Star optional numerator `(j + 1) r (1 - 2 v_j)` (`753 .. 807`). -/
def idxLayerOptNum (j : ℕ) : ℕ := 753 + j
/-- Star optional rate `optY_j = optNum_j / (1 + c_j)` (`808 .. 862`). -/
def idxLayerOptY (j : ℕ) : ℕ := 808 + j
/-- Lagrange prefix product `∏_{i ≤ j} (1 - v_i)` (`863 .. 917`; `j = 54` is full product). -/
def idxLagPrefix (j : ℕ) : ℕ := 863 + j
/-- Lagrange leave-one-out product `∏_{i ≠ j} (1 - v_i)` (`918 .. 972`). -/
def idxLagProd (j : ℕ) : ℕ := 918 + j
/-- Cleared Lagrange-`b` weight `lagProd_j * (1 + c_j) ^ o / 2` (`973 .. 2017`). -/
def idxLagBHalf (j o : ℕ) : ℕ := 973 + j * 19 + o

/-- The allocated scalar leaves suffice for the entire gate system. -/
theorem siteMainUsedScalars_le : siteMainUsedScalars ≤ siteMainScalarLeaves := by
  unfold siteMainUsedScalars siteMainScalarLeaves; omega

/-- The leaf of a scalar used by the compiler is below the fixed overhead. -/
theorem scalarLeaf_lt_overhead_of_lt_used {k : ℕ} (hk : k < siteMainUsedScalars) :
    scalarLeaf k < siteMainOverhead :=
  scalarLeaf_lt_overhead (hk.trans_le siteMainUsedScalars_le)

/-- Pair variable `(scalarRoot, scalarLeaf k)` for scalar leaf `k`. -/
def scalarVar (k : ℕ) : ℕ × ℕ := (scalarRoot, scalarLeaf k)

/-- Factorial in the common denominator of the interpolation weights. -/
def lagrangeFact54 : ℕ := Nat.factorial 54

/-- The master exponent covers the largest tolerance exponent. -/
lemma siteMainM_ge_48M : 48000000 ≤ siteMainM := by
  unfold siteMainM
  have h10 : 1000 ≤ 2 ^ 10 := by norm_num
  have h20 : 1000 * 1000 ≤ 2 ^ 20 := by
    rw [show (20 : ℕ) = 10 + 10 by rfl, pow_add]; exact Nat.mul_le_mul h10 h10
  have h28 : 256 * (1000 * 1000) ≤ 2 ^ 28 := by
    rw [show (28 : ℕ) = 8 + 20 by rfl, pow_add]
    exact Nat.mul_le_mul (by norm_num : 256 ≤ 2 ^ 8) h20
  omega

/-- The scalar root comes after the entire core. -/
lemma scalarBase_ge_coreCount : siteMainCoreCount ≤ scalarBase := by
  unfold scalarBase; omega

/-- The label `coreB` belongs to the ambient terminal set. -/
theorem coreB_lt_n {n b : ℕ} (hn : b + siteMainOverhead ≤ n) (p : Port18) : coreB p < n :=
  (coreB_lt p).trans (by unfold siteMainOverhead at hn; omega)

/-- The label `coreA` belongs to the ambient terminal set. -/
theorem coreA_lt_n {n b : ℕ} (hn : b + siteMainOverhead ≤ n) (p : Port18) : coreA p < n :=
  (coreA_lt p).trans (by unfold siteMainOverhead at hn; omega)

/-- The label `coreC` belongs to the ambient terminal set. -/
theorem coreC_lt_n {n b : ℕ} (hn : b + siteMainOverhead ≤ n) (p : Port18) : coreC p < n :=
  (coreC_lt p).trans (by unfold siteMainOverhead at hn; omega)

/-- The label `coreZ` belongs to the ambient terminal set. -/
theorem coreZ_lt_n {n b : ℕ} (hn : b + siteMainOverhead ≤ n) (p : Port18) : coreZ p < n :=
  (coreZ_lt p).trans (by unfold siteMainOverhead at hn; omega)

/-- The label `coreU` belongs to the ambient terminal set. -/
theorem coreU_lt_n {n b : ℕ} (hn : b + siteMainOverhead ≤ n) : coreU < n := by
  unfold coreU siteMainOverhead at *; omega

/-- The label `coreW` belongs to the ambient terminal set. -/
theorem coreW_lt_n {n b : ℕ} (hn : b + siteMainOverhead ≤ n) : coreW < n := by
  unfold coreW siteMainOverhead at *; omega

/-- The label `scalarRoot` belongs to the ambient terminal set. -/
theorem scalarRoot_lt_n {n b : ℕ} (hn : b + siteMainOverhead ≤ n) : scalarRoot < n := by
  have := scalarBase_add_leaves_lt_overhead; unfold scalarRoot at *; omega

/-- The label `scalarLeaf` belongs to the ambient terminal set. -/
theorem scalarLeaf_lt_n {n b : ℕ} (hn : b + siteMainOverhead ≤ n)
    (k : Fin siteMainUsedScalars) : scalarLeaf k.val < n :=
  (scalarLeaf_lt_overhead_of_lt_used k.isLt).trans_le (by omega)

/-- The label `starSlotIdx` belongs to the ambient terminal set. -/
theorem starSlotIdx_lt_n {n : ℕ} (hn : siteMainOverhead ≤ n)
    (s : StarSlot siteMainArms siteMainTagsPerSide siteMainTagsPerSide) : starSlotIdx s < n :=
  (starSlotIdx_lt_scalarBase s).trans_le
    (by have := scalarBase_add_leaves_lt_overhead; omega)

/-- The scale inequality implies the numerical bound used in the perturbation estimates. -/
lemma a_le_inv_million_of_scale {a : ℝ} (ha0 : 0 < a) (ha : a * (2 : ℝ) ^ rulerScaleExp ≤ 1) :
    a ≤ (1000000 : ℝ)⁻¹ := by
  have hpow : (1000000 : ℝ) ≤ (2 : ℝ) ^ rulerScaleExp := by
    have h20 : (1000000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
    have hle : 20 ≤ rulerScaleExp := by simp [rulerScaleExp]
    exact h20.trans (pow_le_pow_right₀ (by norm_num) hle)
  have h1 : a * 1000000 ≤ 1 := (mul_le_mul_of_nonneg_left hpow ha0.le).trans ha
  rw [inv_eq_one_div, le_div_iff₀ (by norm_num)]; linarith

/-- A ruler scale is at most one millionth. -/
theorem a_le_inv_million {a s : ℝ} (hp : RulerParams a s) : a ≤ (1000000 : ℝ)⁻¹ :=
  a_le_inv_million_of_scale hp.a_pos hp.a_le

/-- Positive integer powers inherit the upper bound on the ruler scale. -/
lemma a_pow_le_inv_million {a s : ℝ} (hp : RulerParams a s) {k : ℕ} (hk : 1 ≤ k) :
    a ^ k ≤ (1000000 : ℝ)⁻¹ :=
  (pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le hk).trans
    (by rw [pow_one]; exact a_le_inv_million hp)

/-- Higher powers of the ruler scale are smaller. -/
lemma a_pow_le_pow {a s : ℝ} (hp : RulerParams a s) {m k : ℕ} (h : k ≤ m) :
    a ^ m ≤ a ^ k :=
  pow_le_pow_of_le_one hp.a_pos.le hp.a_lt_one.le h

end Percolation.SiteMain
