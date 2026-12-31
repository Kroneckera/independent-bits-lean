/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.TenCopy
public import Percolation.Tools.Combinatorics.MaskPartition

/-!
# The rational centre of the three-outlet recursion

We specify the reference matrices, integer weights and elimination schedule.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.LowerBound

open MaskPartition

/-- Numerator of `a₀ = 24107570002 / 10¹¹`. -/
def a0Nat : ℕ := 24107570002

/-- Numerator of `b₀ = 34394056863 / 10¹¹`. -/
def b0Nat : ℕ := 34394056863

/-- Numerator of `c₀ = 13832791045 / 10¹¹`. -/
def c0Nat : ℕ := 13832791045

/-- Common denominator `D₀ = 10¹¹`. -/
def D0Nat : ℕ := 100000000000

/-- The rational center coordinate `a₀ = 24107570002 / 10¹¹`. -/
noncomputable def a0 : ℝ := (a0Nat : ℝ) / (D0Nat : ℝ)

/-- The rational center coordinate `b₀ = 34394056863 / 10¹¹`. -/
noncomputable def b0 : ℝ := (b0Nat : ℝ) / (D0Nat : ℝ)

/-- Integer weight for state `v : Fin 5` at the rational center. -/
def centerWeightNat : Fin 5 → ℕ
  | 0 => b0Nat
  | 1 => c0Nat
  | 2 => c0Nat
  | 3 => c0Nat
  | 4 => a0Nat

/-- The rational center weights match `symThreeWeight a0 b0`. -/
theorem symThreeWeight_a0_b0 (v : Fin 5) :
    symThreeWeight a0 b0 v = (centerWeightNat v : ℝ) / (D0Nat : ℝ) := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [symThreeWeight, centerWeightNat, a0, b0, a0Nat, b0Nat, c0Nat, D0Nat]

/-- The four representative copy indices in `Fin 10`: `C = 0`, `U₀ = 1`, `V₀ = 4`,
`W₀ = 7`. -/
def roleIndex : Fin 4 → Fin 10
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 7

/-- The four displayed `4 × 4` integer matrices `K_C, K_{U₀}, K_{V₀}, K_{W₀}` (in units
of `10⁻⁶`) from equation (4) of the source. -/
def KInt : Fin 4 → Fin 4 → Fin 4 → ℤ
  | 0 => ![ ![41085, -3404, -18776, 8675],
            ![-18776, 41085, -3404, 8675],
            ![-3404, -18776, 41085, 8675],
            ![55376, 55376, 55376, 121174] ]
  | 1 => ![ ![9181, -80581, -130795, -154978],
            ![-304, 78936, 57903, 95223],
            ![724, 23029, 104585, 94118],
            ![13433, 90884, 148680, 193513] ]
  | 2 => ![ ![54343, -154315, -150419, -197532],
            ![-5190, 29754, 186725, 121141],
            ![-842, 192990, 31377, 128652],
            ![37410, 175574, 169256, 298373] ]
  | 3 => ![ ![3209, -14539, -2361, -11863],
            ![-24460, 1080, -26466, -34850],
            ![32474, 29250, 39730, 70258],
            ![42629, 52006, 48281, 104532] ]

/-- The four rational reference matrices `K_r = 10⁻⁶ KInt r` as real matrices. -/
noncomputable def KMat (r u v : Fin 4) : ℝ :=
  (KInt r u v : ℝ) / (10 ^ 6 : ℝ)

/-- Apply one of the five states of a triple `(b₀, b₁, b₂)` to a partition list. -/
def joinState (b₀ b₁ b₂ : ℕ) (st : ℕ) (p : List ℕ) : List ℕ :=
  match st with
  | 0 => p
  | 1 => mergePair b₁ b₂ p
  | 2 => mergePair b₀ b₂ p
  | 3 => mergePair b₀ b₁ p
  | _ => mergePair b₁ b₂ (mergePair b₀ b₁ p)

/-- Insert `(k, v)` into a key-sorted association list, summing values on duplicate keys. -/
def ins1 (k v : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(k, v)]
  | (k', v') :: xs =>
    if k == k' then (k', v' + v) :: xs
    else if k < k' then (k, v) :: (k', v') :: xs
    else (k', v') :: ins1 k v xs

/-- Fuelled merge of two sorted association lists, summing values on equal keys. -/
def mergeAux : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _ => []
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, (k1, v1) :: xs, (k2, v2) :: ys =>
    if k1 == k2 then (k1, v1 + v2) :: mergeAux f xs ys
    else if k1 < k2 then (k1, v1) :: mergeAux f xs ((k2, v2) :: ys)
    else (k2, v2) :: mergeAux f ((k1, v1) :: xs) ys

/-- Pairwise merge of a list of sorted association lists. -/
def mergePairs : List (List (ℕ × ℕ)) → List (List (ℕ × ℕ))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeAux (x.length + y.length) x y :: mergePairs rest

/-- Repeated pairwise merge to reduce a list of sorted association lists into one. -/
def mergeAll : ℕ → List (List (ℕ × ℕ)) → List (ℕ × ℕ)
  | 0, _ => []
  | _, [] => []
  | _, [x] => x
  | f + 1, xs => mergeAll f (mergePairs xs)

/-- Expand one DP entry over all five states of a triple with the rational center weights. -/
def expandAll (b₀ b₁ b₂ keep : ℕ) (code val : ℕ) : List (ℕ × ℕ) :=
  let p := unpack code
  let p3 := mergePair b₀ b₁ p
  let l0 := [(restrictCode keep p, val * b0Nat)]
  let l1 := ins1 (restrictCode keep (mergePair b₁ b₂ p)) (val * c0Nat) l0
  let l2 := ins1 (restrictCode keep (mergePair b₀ b₂ p)) (val * c0Nat) l1
  let l3 := ins1 (restrictCode keep p3) (val * c0Nat) l2
  ins1 (restrictCode keep (mergePair b₁ b₂ p3)) (val * a0Nat) l3

/-- One DP step summing over all five states of copy `(b₀, b₁, b₂)`. -/
def runStepAll (b₀ b₁ b₂ keep : ℕ) (st : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let ls := st.map fun (c, v) => expandAll b₀ b₁ b₂ keep c v
  mergeAll ls.length ls

/-- One DP step fixing copy `(b₀, b₁, b₂)` to state `fixV` (weight `1`). -/
def runStepFixed (b₀ b₁ b₂ keep fixV : ℕ) (st : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let ls := st.map fun (c, v) => [(restrictCode keep (joinState b₀ b₁ b₂ fixV (unpack c)), v)]
  mergeAll ls.length ls

/-- The ten steps in elimination order `U₀, W₂, C, U₂, W₁, V₂, V₀, V₁, W₀, U₁`,
storing `(copyIdx, mask₀, mask₁, mask₂, keepMask)`. -/
def dpSchedule : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (1, 1, 8, 64, 4095),
    (9, 32, 64, 512, 4031),
    (0, 8, 16, 32, 4031),
    (3, 4, 32, 256, 3999),
    (8, 16, 256, 2048, 3743),
    (6, 4, 2048, 512, 3743),
    (4, 1, 512, 1024, 3231),
    (5, 2, 1024, 2048, 1183),
    (7, 8, 128, 1024, 151),
    (2, 2, 16, 128, 7) ]

/-- Run the ten-step DP conditioning copy `fixCopy` to state `fixV`. -/
def runCond (fixCopy fixV : ℕ) : List (ℕ × ℕ) :=
  dpSchedule.foldl (fun st (cidx, b₀, b₁, b₂, keep) =>
    if cidx == fixCopy then runStepFixed b₀ b₁ b₂ keep fixV st
    else runStepAll b₀ b₁ b₂ keep st) [(0, 1)]

/-- Look up the natural-number weight of output state `u : Fin 5` in a final DP output list. -/
def lookupOut (l : List (ℕ × ℕ)) (u : Fin 5) : ℕ :=
  let code : ℕ := match u with
    | 0 => 0
    | 1 => 6
    | 2 => 5
    | 3 => 3
    | 4 => 7
  match l.find? (fun p => p.1 == code) with
  | some (_, v) => v
  | none => 0

/-- A DP state list is well-formed if its keys are strictly sorted and all its keys are valid
packed codes of masks inside `keep`. -/
def ValidState (keep : ℕ) (st : List (ℕ × ℕ)) : Prop :=
  st.Pairwise (fun p q => p.1 < q.1) ∧ ∀ p ∈ st, ValidMasks (unpack p.1) ∧
    ∀ m ∈ unpack p.1, (m &&& keep) = m

/-- Evaluation of a DP state list against a real functional of `Setoid (Fin 12)`. -/
def evalList (st : List (ℕ × ℕ)) (f : Setoid (Fin 12) → ℝ) : ℝ :=
  (st.map fun p => (p.2 : ℝ) * f (codeToSetoid p.1)).sum

end Percolation.Influence.LowerBound
