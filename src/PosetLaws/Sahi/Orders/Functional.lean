/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Sahi.Functional
public import PosetLaws.Tools.Combinatorics.PartitionSum
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Sahi's functionals of all orders

For functions `f₁, …, fₙ` let `f_B = ∏ j ∈ B, f_j`. **Sahi's functional of order `n`** is
`Eₙ(f₁, …, fₙ) = ∑ π, (-1)^(|π| - 1) ∏ B ∈ π, (|B| - 1)! E f_B`, the sum over the partitions `π` of
the index set into nonempty blocks. It is a signed sum over permutations: see
`PosetLaws/Sahi/Orders/Permutations.lean`.

The functional depends only on the numbers `m B = E f_B`. So it is defined for an arbitrary set
function `m` and an arbitrary finite set `S` of indices (`sahiSum m S`), and then for functions on a
finite set with a mass vector (`sahi μ f`). For events `A_j` on a probability space `P` take
`m B = P (⋂ j ∈ B, A j)`. The sign is written as `(-1)^(|π| + 1)`; then the empty set has the value
`-1`, and all recursions hold without exceptions.

* `sahiSum_eq_neg_sum_block`, `sahiSum_insert`: recursion over the block of one element.
* `sahiSum_sub_sahiSum`: what a change of `m` at the sets that contain a given element does.
* `sahiSum_singleton`, `sahiSum_pair`, `sahiSum_triple`: orders one, two and three. So `sahi` is the
  mean, the covariance and `sahiThree` for one, two and three functions (`sahi_fin_one`,
  `sahi_fin_two`, `sahi_fin_three`).
* `sahiMultilinear`: the functional is linear in each function; `sahi_comp_equiv`: it does not
  change if the functions are renumbered.
* `sahiPowerSum`, `sahiPower`: the scale `Eₙ^(q)`, with the weights `countWeight` and `blockWeight`,
  that contains Sahi's functional for `q = 0`. Its theorems are in `Sahi/Orders/Scale`.

See `GUIDE.md` §13.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset Finpartition Nat PosetLaws.Laws

variable {ι R : Type*} [DecidableEq ι]

section SetFunctions

variable [CommRing R] {m m' : Finset ι → R} {S : Finset ι}

/-- **Sahi's functional** of a set function `m` on a finite set `S` of indices:
`∑ π, (-1)^(|π| - 1) ∏ B ∈ π, (|B| - 1)! m B`, the sum over the partitions `π` of `S`. -/
def sahiSum (m : Finset ι → R) (S : Finset ι) : R :=
  ∑ π : Finpartition S, (-1) ^ (#π.parts + 1) * ∏ B ∈ π.parts, ((#B - 1)! : R) * m B

/-- Sahi's functional as a weighted sum over partitions. -/
theorem sahiSum_eq_weightedSum (m : Finset ι → R) (S : Finset ι) :
    sahiSum m S = weightedSum (fun k => (-1) ^ (k + 1)) (fun B => ((#B - 1)! : R) * m B) S := rfl

/-- Only the values at the nonempty subsets of `S` count. -/
theorem sahiSum_congr (h : ∀ B ⊆ S, B.Nonempty → m B = m' B) : sahiSum m S = sahiSum m' S := by
  rw [sahiSum_eq_weightedSum, sahiSum_eq_weightedSum,
    weightedSum_congr fun B hB hB' => by rw [h B hB hB']]

/-- The empty set of indices has the value `-1`. -/
@[simp]
theorem sahiSum_empty (m : Finset ι → R) : sahiSum m ∅ = -1 := by
  simp [sahiSum_eq_weightedSum]

private theorem weightedSum_succ (m : Finset ι → R) (S : Finset ι) :
    weightedSum (fun k => (-1) ^ (k + 1 + 1)) (fun B => ((#B - 1)! : R) * m B) S =
      -sahiSum m S := by
  rw [sahiSum_eq_weightedSum, ← neg_one_mul (weightedSum _ _ S), mul_weightedSum]
  exact weightedSum_congr_weight _ fun k _ _ => pow_succ' _ _

/-- Recursion over the block `T` of an element `i`. -/
theorem sahiSum_eq_neg_sum_block {i : ι} (hi : i ∈ S) (m : Finset ι → R) :
    sahiSum m S =
      -∑ T ∈ S.powerset with i ∈ T, ((#T - 1)! : R) * m T * sahiSum m (S \ T) := by
  rw [sahiSum_eq_weightedSum, weightedSum_eq_sum_block hi, ← sum_neg_distrib]
  exact sum_congr rfl fun T _ => by rw [weightedSum_succ, mul_neg]

/-- Recursion over the block `T ∪ {x}` of a new element `x`. -/
theorem sahiSum_insert {x : ι} (hx : x ∉ S) (m : Finset ι → R) :
    sahiSum m (insert x S) =
      -∑ T ∈ S.powerset, ((#T)! : R) * m (insert x T) * sahiSum m (S \ T) := by
  rw [sahiSum_eq_weightedSum, weightedSum_insert_eq_sum_block hx, ← sum_neg_distrib]
  refine sum_congr rfl fun T hT => ?_
  rw [weightedSum_succ, mul_neg, card_insert_of_notMem fun h => hx (mem_powerset.1 hT h),
    Nat.add_sub_cancel]

/-- If two set functions agree on the sets without the element `i`, then the difference of their
functionals is a sum over the sets that contain `i`. -/
theorem sahiSum_sub_sahiSum {i : ι} (hi : i ∈ S) (h : ∀ B ⊆ S, i ∉ B → m' B = m B) :
    sahiSum m' S - sahiSum m S =
      -∑ T ∈ S.powerset with i ∈ T, ((#T - 1)! : R) * (m' T - m T) * sahiSum m (S \ T) := by
  rw [sahiSum_eq_neg_sum_block hi, sahiSum_eq_neg_sum_block hi, neg_sub_neg, ← neg_sub,
    ← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun T hT => ?_)
  have : sahiSum m' (S \ T) = sahiSum m (S \ T) := sahiSum_congr fun B hB _ =>
    h B (hB.trans sdiff_subset) fun hiB => (mem_sdiff.1 (hB hiB)).2 (mem_filter.1 hT).2
  rw [this]
  ring

/-- A factor `c` of `m` at all sets that contain the element `i` is a factor of the functional. -/
theorem sahiSum_eq_mul_of_mem {i : ι} (hi : i ∈ S) (c : R) (h : ∀ B ⊆ S, i ∈ B → m' B = c * m B)
    (h' : ∀ B ⊆ S, i ∉ B → m' B = m B) : sahiSum m' S = c * sahiSum m S := by
  rw [sahiSum_eq_neg_sum_block hi, sahiSum_eq_neg_sum_block hi, mul_neg, mul_sum]
  refine congrArg _ (sum_congr rfl fun T hT => ?_)
  obtain ⟨hTS, hiT⟩ := mem_filter.1 hT
  rw [h T (mem_powerset.1 hTS) hiT, sahiSum_congr (m := m') (m' := m) fun B hB _ =>
    h' B (hB.trans sdiff_subset) fun hiB => (mem_sdiff.1 (hB hiB)).2 hiT]
  ring

/-- **Insertion of an element that does not change the numbers `m B`** multiplies the functional by
`|S| - m {x}`. -/
theorem sahiSum_insert_of_forall {x : ι} (hx : x ∉ S)
    (h : ∀ B ⊆ S, B.Nonempty → m (insert x B) = m B) :
    sahiSum m (insert x S) = (#S - m {x}) * sahiSum m S := by
  rw [sahiSum_eq_weightedSum, weightedSum_insert_of_forall hx _ (q := 0), sahiSum_eq_weightedSum,
    mul_weightedSum]
  · refine weightedSum_congr_weight _ fun k _ _ => ?_
    simp only [card_singleton, Nat.sub_self, factorial_zero, cast_one, one_mul, mul_zero, sub_zero]
    ring
  · intro B hB hB'
    rw [h B hB hB', card_insert_of_notMem fun hxB => hx (hB hxB), Nat.add_sub_cancel,
      ← mul_factorial_pred hB'.card_ne_zero, cast_mul]
    ring

/-- The functional of the image of `S` under an embedding `e`. -/
theorem sahiSum_map {κ : Type*} [DecidableEq κ] (e : κ ↪ ι) (m : Finset ι → R) (S : Finset κ) :
    sahiSum m (S.map e) = sahiSum (fun B => m (B.map e)) S := by
  simp only [sahiSum_eq_weightedSum, weightedSum_map, card_map]

/-- Order one: the functional is the value of `m`. -/
theorem sahiSum_singleton (m : Finset ι → R) (i : ι) : sahiSum m {i} = m {i} := by
  simp [sahiSum_eq_weightedSum, weightedSum_singleton]

/-- Order two: the functional is the covariance `m {i, j} - m {i} m {j}`. -/
theorem sahiSum_pair {i j : ι} (hij : i ≠ j) (m : Finset ι → R) :
    sahiSum m {i, j} = m {i, j} - m {i} * m {j} := by
  simp [sahiSum_eq_weightedSum, weightedSum_pair hij, card_pair hij]
  ring

/-- Order three: the five partitions of a set with three elements. -/
theorem sahiSum_triple {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (m : Finset ι → R) :
    sahiSum m {i, j, k} = 2 * m {i, j, k} - m {i, j} * m {k} - m {i, k} * m {j} -
      m {j, k} * m {i} + m {i} * m {j} * m {k} := by
  simp [sahiSum_eq_weightedSum, weightedSum_triple hij hik hjk, card_pair hij, card_pair hik,
    card_pair hjk, card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩]
  ring

/-! ### The scale between Harris and Sahi -/

/-- The weight `(-1)^(k - 1) (1 - q) (1 - 2 q) ⋯ (1 - (k - 1) q)` of `k` blocks. -/
def countWeight (q : R) (k : ℕ) : R := (-1) ^ (k + 1) * ∏ i ∈ Ico 1 k, (1 - i * q)

/-- The weight `(1 - q) (2 - q) ⋯ (b - 1 - q)` of a block with `b` elements. -/
def blockWeight (q : R) (b : ℕ) : R := ∏ i ∈ Ico 1 b, ((i : R) - q)

/-- **The scale**: the functional `∑ π, (-1)^(|π| - 1) ∏_{1 ≤ i < |π|} (1 - i q) ∏ B ∈ π,
∏_{1 ≤ i < |B|} (i - q) m B` of a set function `m`, the sum over the partitions `π` of `S`. -/
def sahiPowerSum (q : R) (m : Finset ι → R) (S : Finset ι) : R :=
  weightedSum (countWeight q) (fun B => blockWeight q #B * m B) S

end SetFunctions

/-! ### Functions on a finite set -/

section Functions

variable {Ω : Type*} [Fintype Ω] [Fintype ι]

/-- **Sahi's functional** `Eₙ(f₁, …, fₙ) = ∑ π, (-1)^(|π| - 1) ∏ B ∈ π, (|B| - 1)! E[∏ j ∈ B, f_j]`
for the masses `μ` on a finite set. -/
def sahi (μ : Ω → ℝ) (f : ι → Ω → ℝ) : ℝ := sahiSum (fun B => mean μ (∏ j ∈ B, f j)) univ

/-- The functional of functions is the functional of the set function `B ↦ E[∏ j ∈ B, f_j]`. -/
theorem sahi_def (μ : Ω → ℝ) (f : ι → Ω → ℝ) :
    sahi μ f = sahiSum (fun B => mean μ (∏ j ∈ B, f j)) univ := rfl

/-- **Renumbering the functions** does not change the functional. -/
theorem sahi_comp_equiv {κ : Type*} [DecidableEq κ] [Fintype κ] (e : κ ≃ ι) (μ : Ω → ℝ)
    (f : ι → Ω → ℝ) : sahi μ (fun k => f (e k)) = sahi μ f := by
  rw [sahi_def, sahi_def, ← map_univ_equiv e, sahiSum_map]
  simp only [prod_map, Equiv.coe_toEmbedding]

/-- `E₁(f) = E f`. -/
theorem sahi_fin_one (μ : Ω → ℝ) (f : Fin 1 → Ω → ℝ) : sahi μ f = mean μ (f 0) := by
  rw [sahi_def, show (univ : Finset (Fin 1)) = {0} from rfl, sahiSum_singleton, prod_singleton]

/-- `E₂(f, g) = Cov(f, g)`. -/
theorem sahi_fin_two (μ : Ω → ℝ) (f : Fin 2 → Ω → ℝ) : sahi μ f = cov μ (f 0) (f 1) := by
  rw [sahi_def, show (univ : Finset (Fin 2)) = {0, 1} from rfl, sahiSum_pair (by decide),
    prod_pair (by decide), prod_singleton, prod_singleton, cov]

/-- **For three functions** `sahi` is `sahiThree`. -/
theorem sahi_fin_three (μ : Ω → ℝ) (f : Fin 3 → Ω → ℝ) :
    sahi μ f = sahiThree μ (f 0) (f 1) (f 2) := by
  rw [sahi_def, show (univ : Finset (Fin 3)) = {0, 1, 2} from rfl,
    sahiSum_triple (by decide) (by decide) (by decide), sahiThree,
    prod_insert (by decide), prod_pair (by decide), prod_pair (by decide), prod_pair (by decide),
    prod_singleton, prod_singleton, prod_singleton, mul_assoc (f 0)]

private theorem sahi_update (μ : Ω → ℝ) (f : ι → Ω → ℝ) (i : ι) (r s : ℝ) (g h : Ω → ℝ) :
    sahi μ (Function.update f i (r • g + s • h)) =
      r * sahi μ (Function.update f i g) + s * sahi μ (Function.update f i h) := by
  simp only [sahi_def, sahiSum_eq_weightedSum]
  refine weightedSum_eq_add_of_mem (mem_univ i) _ r s (fun B _ hB => ?_) (fun B _ hB => ?_)
    fun B _ hB => ?_
  · rw [prod_update_of_mem hB, prod_update_of_mem hB, prod_update_of_mem hB, add_mul,
      smul_mul_assoc, smul_mul_assoc, mean_add, mean_smul, mean_smul]
    ring
  all_goals rw [prod_update_of_notMem hB, prod_update_of_notMem hB]

/-- Sahi's functional is linear in each function. -/
def sahiMultilinear (ι : Type*) [d : DecidableEq ι] [Fintype ι] (μ : Ω → ℝ) :
    (∀ _ : ι, Ω → ℝ) →ₘₗ[ℝ] ℝ where
  toFun := sahi μ
  map_update_add' := by
    intro inst f i g h
    obtain rfl : inst = d := Subsingleton.elim _ _
    simpa using sahi_update μ f i 1 1 g h
  map_update_smul' := by
    intro inst f i c g
    obtain rfl : inst = d := Subsingleton.elim _ _
    simpa using sahi_update μ f i c 0 g 0

/-- The values of the multilinear map are those of the functional. -/
@[simp]
theorem sahiMultilinear_apply (μ : Ω → ℝ) (f : ι → Ω → ℝ) :
    sahiMultilinear ι μ f = sahi μ f := rfl

/-- **The scale for functions**: `Eₙ^(q)(f₁, …, fₙ)` for the masses `μ` on a finite set. -/
def sahiPower (q : ℝ) (μ : Ω → ℝ) (f : ι → Ω → ℝ) : ℝ :=
  sahiPowerSum q (fun B => mean μ (∏ j ∈ B, f j)) univ

end Functions

end PosetLaws.Sahi
