/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mrdp.Jones.NineUnknowns
public import Mrdp.Jones.Pell.Degree
public import Mrdp.NumberTheory.Dioph.RelationCombiningDegree

/-!
# The degree of Jones's polynomial with nine unknowns

J. P. Jones, *Universal Diophantine equation*, J. Symbolic Logic 47 (1982), §3, p. 563, computes
the degree `47216 · 5^ν + 9728` of his polynomial `M₂` of (3.14) for a representation with `ν`
unknowns and degree `4`. This file bounds the total degree of the polynomial of (3.14) as built in
`Mrdp.Jones.NineUnknowns` (`Mrdp.Jones.NineUnknowns.nineUnknownsPoly`): it is at most
`306000 · 5^ν + 29196` (`Mrdp.Jones.NineUnknowns.totalDegree_nineUnknownsPoly_le`). The bound is
structural (the degree of a sum is at most the maximum, of a product at most the sum) and is
attained.

The quantities of §3 have degrees affine in `5^ν`. For the code, `N ≤ 56 · 5^ν + 4` and
`R ≤ 152 · 5^ν + 16`; from this `Mrdp.Jones.PellVars.DegreeLE` gives for the inputs of the
relation-combining polynomial `sq₁ ≤ 2560 · 5^ν + 238`, `sq₂ ≤ 16448 · 5^ν + 1572`,
`J F ≤ 4600 · 5^ν + 436`, dividend `≤ 4376 · 5^ν + 420`, gap `≤ 1508 · 5^ν + 139`, and
`Dioph.totalDegree_aeval_relationCombiningPoly_le` gives the bound.

## Main statements

* `Mrdp.Jones.NineUnknowns.totalDegree_nineUnknownsPoly_le`.
-/

@[expose] public section

open MvPolynomial Finset

namespace Mrdp.Jones.NineUnknowns

variable (d : Setup)

/-- The degree of `b = x + ε`. -/
theorem totalDegree_b : (varsX.b).totalDegree ≤ 1 := by
  rw [Vars.b]
  exact totalDegree_add_le_of_le (totalDegree_X_le_one 0) (totalDegree_X_le_one 7)

/-- The degree of `B = β b⁴` (M1). -/
theorem totalDegree_B : (d.B varsX.b).totalDegree ≤ 4 := by
  have := totalDegree_b
  apply Nat.le_trans
  · rewrite [Setup.B]; total_degree_bound
  · norm_num

/-- The degree of the code `c = 1 + x B + g` (M2). -/
theorem totalDegree_code : (d.code varsX.x varsX.b varsX.g).totalDegree ≤ 5 := by
  have := totalDegree_B d
  have : varsX.x.totalDegree ≤ 1 := totalDegree_X_le_one _
  have : varsX.g.totalDegree ≤ 1 := totalDegree_X_le_one _
  apply Nat.le_trans
  · rewrite [Setup.code]; total_degree_bound
  · norm_num

private theorem top_eq : d.top = 5 * 5 ^ d.ν := by
  rw [Setup.top, pow_succ]
  ring

/-- The degree of `D₀ = ∑* P_α B ^ (5 ^ (ν + 1) - e(α))` (M5). -/
theorem totalDegree_D₀ : (d.D₀ varsX.b).totalDegree ≤ 20 * 5 ^ d.ν := by
  have hB := totalDegree_B d
  have htop := top_eq d
  rw [Setup.D₀]
  refine totalDegree_finsetSum_le fun α _ => ?_
  refine (totalDegree_mul_le_of_le (totalDegree_intCast_le (d.Pc α) (n := 0))
    (totalDegree_pow_le_of_le _ hB le_rfl) le_rfl).trans ?_
  omega

/-- The degree of the bound `2 b B ^ 5 ^ ν` (3.8). -/
theorem totalDegree_cap : (d.cap varsX.b).totalDegree ≤ 4 * 5 ^ d.ν + 1 := by
  have := totalDegree_b
  have := totalDegree_B d
  apply Nat.le_trans
  · rewrite [Setup.cap]; total_degree_bound
  · norm_num; omega

/-- The degree of `S₁ = 2 c⁴ D₀ + B ∑_{i < L} B ^ i` (M6), (M7). -/
theorem totalDegree_S₁ : (d.S₁ varsX.x varsX.b varsX.g).totalDegree ≤ 36 * 5 ^ d.ν + 4 := by
  have := totalDegree_code d
  have := totalDegree_D₀ d
  have hB := totalDegree_B d
  have hsum : (∑ i ∈ range d.len, d.B varsX.b ^ i).totalDegree ≤ 36 * 5 ^ d.ν := by
    refine totalDegree_finsetSum_le fun i hi => (totalDegree_pow_le_of_le i hB le_rfl).trans ?_
    have := mem_range.1 hi
    rw [Setup.len] at this
    omega
  have hF : 1 ≤ 5 ^ d.ν := Nat.one_le_pow _ _ (by norm_num)
  apply Nat.le_trans
  · rewrite [Setup.S₁]; total_degree_bound
  · norm_num; omega

/-- The degree of `T₁ = (B - 2) B ^ 5 ^ (ν + 1)` (M8). -/
theorem totalDegree_T₁ : (d.T₁ varsX.b).totalDegree ≤ 20 * 5 ^ d.ν + 4 := by
  have := totalDegree_B d
  have := top_eq d
  apply Nat.le_trans
  · rewrite [Setup.T₁]; total_degree_bound
  · norm_num; omega

/-- The degree of `N₁ = 2 B ^ L` (M9). -/
theorem totalDegree_N₁ : (d.N₁ varsX.b).totalDegree ≤ 36 * 5 ^ d.ν + 4 := by
  have := totalDegree_B d
  apply Nat.le_trans
  · rewrite [Setup.N₁, Setup.len]; total_degree_bound
  · norm_num; omega

/-- The degree of the mask `M₁` ((M4), (M11)). -/
theorem totalDegree_M₁ : (d.M₁ varsX.b).totalDegree ≤ 4 * 5 ^ d.ν + 4 := by
  have := totalDegree_b
  have hB := totalDegree_B d
  have hsum : (∑ j ∈ d.maskSet, d.B varsX.b ^ j).totalDegree ≤ 4 * 5 ^ d.ν := by
    refine totalDegree_finsetSum_le fun j hj => (totalDegree_pow_le_of_le j hB le_rfl).trans ?_
    have := mem_range.1 (d.maskSet_subset hj)
    omega
  apply Nat.le_trans
  · rewrite [Setup.M₁]; total_degree_bound
  · norm_num; omega

/-- The degree of `N₂ = B ^ 5 ^ (ν + 1)` (M12). -/
theorem totalDegree_N₂ : (d.N₂ varsX.b).totalDegree ≤ 20 * 5 ^ d.ν := by
  have := totalDegree_B d
  have := top_eq d
  apply Nat.le_trans
  · rewrite [Setup.N₂]; total_degree_bound
  · omega

/-- The degree of `S = S₁ + g N₁` (M13). -/
theorem totalDegree_S : (d.S varsX.x varsX.b varsX.g).totalDegree ≤ 36 * 5 ^ d.ν + 5 := by
  have := totalDegree_S₁ d
  have := totalDegree_N₁ d
  have : varsX.g.totalDegree ≤ 1 := totalDegree_X_le_one _
  apply Nat.le_trans
  · rewrite [Setup.S]; total_degree_bound
  · norm_num; omega

/-- The degree of `T = T₁ + M₁ N₁` (M14). -/
theorem totalDegree_T : (d.T varsX.b).totalDegree ≤ 40 * 5 ^ d.ν + 8 := by
  have := totalDegree_T₁ d
  have := totalDegree_M₁ d
  have := totalDegree_N₁ d
  apply Nat.le_trans
  · rewrite [Setup.T]; total_degree_bound
  · norm_num; omega

/-- The degree of `N = N₁ N₂` (M15). -/
theorem totalDegree_N : (d.N varsX.b).totalDegree ≤ 56 * 5 ^ d.ν + 4 := by
  have := totalDegree_N₁ d
  have := totalDegree_N₂ d
  apply Nat.le_trans
  · rewrite [Setup.N]; total_degree_bound
  · omega

/-- The degree of `R = S (N² − N) + (T + 1)(N² − 1)` (M16). -/
theorem totalDegree_R : (d.R varsX.x varsX.b varsX.g).totalDegree ≤ 152 * 5 ^ d.ν + 16 := by
  have := totalDegree_S d
  have := totalDegree_T d
  have := totalDegree_N d
  apply Nat.le_trans
  · rewrite [Setup.R]; total_degree_bound
  · omega

/-- The degrees of the arguments of the Pell part. -/
theorem degreeLE_pell :
    (varsX.pell d).DegreeLE (152 * 5 ^ d.ν + 16) (56 * 5 ^ d.ν + 4) (152 * 5 ^ d.ν + 16) where
  R := totalDegree_R d
  N := totalDegree_N d
  b := totalDegree_b
  h := totalDegree_X_le_one _
  i := totalDegree_X_le_one _
  j := totalDegree_X_le_one _
  s := totalDegree_X_le_one _
  w := totalDegree_X_le_one _
  φ := (totalDegree_X_le_one _).trans (by omega)
  r_le := le_rfl
  two_le := by omega

/-- **The degree of Jones's polynomial with nine unknowns**: the polynomial of (3.14) built from a
representation with `ν` unknowns has total degree at most `306000 · 5^ν + 29196`. -/
theorem totalDegree_nineUnknownsPoly_le :
    (nineUnknownsPoly d).totalDegree ≤ 306000 * 5 ^ d.ν + 29196 := by
  have hp := degreeLE_pell d
  refine (Dioph.totalDegree_aeval_relationCombiningPoly_le (q := 2) (substRC d)
    (a := 8224 * 5 ^ d.ν + 786) (s := 4600 * 5 ^ d.ν + 436) (t := 4376 * 5 ^ d.ν + 420)
    (r := 1508 * 5 ^ d.ν + 139) (e := 1) (fun i => ?_) ?_ ?_ ?_ ?_).trans ?_
  · fin_cases i
    · exact hp.totalDegree_sq₁.trans (by omega)
    · exact hp.totalDegree_sq₂.trans (by omega)
  · exact hp.totalDegree_divisor.trans (by omega)
  · exact hp.totalDegree_dividend.trans (by omega)
  · exact (hp.totalDegree_gap (totalDegree_cap d) (totalDegree_X_le_one _)).trans (by omega)
  · exact totalDegree_sub_le_of_le (totalDegree_X_le_one _) (le_of_eq totalDegree_one |>.trans
      (Nat.zero_le 1))
  · omega

end Mrdp.Jones.NineUnknowns
