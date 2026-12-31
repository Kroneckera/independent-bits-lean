/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Stars.PointedIndependence
public import Percolation.Law.StarCenter
public import Percolation.Tools.Order.FreeClassCount

/-!
# Linear response to two stars

The lower sums of the marginal star law normalize its marked-block probabilities. The
separation coefficients combine two such readings into a linear form on signed laws.
See `GUIDE.md` §§3.8 and 10.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

/-- Two prescribed colours and `k - 2` free classes. -/
def sepCoeff (k : ℕ) : ℝ := (-1 : ℝ) ^ (k - 2) * ((k - 2).factorial : ℝ)

/-- The two-colour weight expressed in terms of the total number of classes. -/
theorem sepCoeff_eq_colourWeight (k : ℕ) :
    sepCoeff k = (Setoid.colourWeight 2 (k - 2) : ℝ) := by
  rw [sepCoeff, Setoid.colourWeight_two]; push_cast; rfl

/-- Two classes leave no colour to sum over. -/
@[simp] theorem sepCoeff_two : sepCoeff 2 = 1 := by simp [sepCoeff]

/-- A single free class contributes a minus sign. -/
@[simp] theorem sepCoeff_three : sepCoeff 3 = -1 := by simp [sepCoeff]

/-- The separation weight never vanishes. -/
theorem sepCoeff_ne_zero (k : ℕ) : sepCoeff k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Recurrence on adjoining a free class. -/
theorem sepCoeff_succ {k : ℕ} (hk : 2 ≤ k) :
    sepCoeff (k + 1) = -((k - 1 : ℕ) : ℝ) * sepCoeff k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [sepCoeff, Nat.add_right_comm k 2 1, Nat.add_sub_cancel, Nat.add_succ_sub_one,
    Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_succ]
  ring

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Coefficient of the lower sum at `π` in the separation reading. -/
noncomputable def pairedCoeff (π : Setoid A) (t s : A → ℝ) : ℝ :=
  if π = ⊤ then 1 - starPointedVal ⊤ univ t * starPointedVal ⊤ univ s
  else sepCoeff (blockSet π).card * ∑ L ∈ blockSet π, ∑ K ∈ (blockSet π).erase L,
    starPointedVal π L t * starPointedVal π K s

/-- The top term excludes pairs in which both centres have open arms. -/
@[simp] theorem pairedCoeff_top (t s : A → ℝ) :
    pairedCoeff ⊤ t s = 1 - starPointedVal ⊤ univ t * starPointedVal ⊤ univ s :=
  ite_eq_left rfl

/-- At a proper partition the centres must mark distinct blocks. -/
theorem pairedCoeff_of_ne_top {π : Setoid A} (h : π ≠ ⊤) (t s : A → ℝ) :
    pairedCoeff π t s = sepCoeff (blockSet π).card *
      ∑ L ∈ blockSet π, ∑ K ∈ (blockSet π).erase L, starPointedVal π L t * starPointedVal π K s :=
  ite_eq_right h

/-- The paired separation reading as a linear form on signed partition laws. -/
noncomputable def pairedResponse (t s : A → ℝ) : (Setoid A → ℝ) →ₗ[ℝ] ℝ :=
  ∑ π : Setoid A, pairedCoeff π t s • lowerSum π

/-- Evaluation in lower-sum coordinates. -/
theorem pairedResponse_apply (t s : A → ℝ) (lam : Setoid A → ℝ) :
    pairedResponse t s lam = ∑ π : Setoid A, pairedCoeff π t s * lowerSum π lam := by
  simp only [pairedResponse, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The top term and the contribution from distinct marked blocks. -/
theorem pairedResponse_eq (t s : A → ℝ) (lam : Setoid A → ℝ) :
    pairedResponse t s lam =
      lowerSum (⊤ : Setoid A) lam * (1 - starPointedVal ⊤ univ t * starPointedVal ⊤ univ s) +
      ∑ π ∈ univ.erase (⊤ : Setoid A), sepCoeff (blockSet π).card * lowerSum π lam *
        ∑ L ∈ blockSet π, ∑ K ∈ (blockSet π).erase L,
          starPointedVal π L t * starPointedVal π K s := by
  rw [pairedResponse_apply, ← add_sum_erase _ _ (mem_univ ⊤), pairedCoeff_top, mul_comm]
  refine congrArg (_ + ·) (sum_congr rfl fun π hπ => ?_)
  rw [pairedCoeff_of_ne_top (ne_of_mem_erase hπ), mul_right_comm]

/-- Mass of an exact set of open arms, with the centre retained or forgotten. -/
noncomputable def armMass (t : A → ℝ) (S : Finset A) : ℝ :=
  (∏ i ∈ S, t i) * ∏ i ∈ Sᶜ, (1 - t i)

/-- The mass of no open arms. -/
@[simp] theorem armMass_empty (t : A → ℝ) : armMass t ∅ = ∏ i, (1 - t i) := by
  rw [armMass, prod_empty, compl_empty, one_mul]

/-- Indicator that the open arms form a nonempty subset of `L`. -/
noncomputable def marks (L S : Finset A) : ℝ := if S.Nonempty ∧ S ⊆ L then 1 else 0

omit [Fintype A] in
/-- No open arms means no mark. -/
@[simp] theorem marks_empty (L : Finset A) : marks L ∅ = 0 := by simp [marks]

open scoped Classical in
/-- Marking a block means that one specified arm is in it and all arms agree with it. -/
theorem marks_eq {π : Setoid A} {K S : Finset A} {x : A} (hx : x ∈ S)
    (hK : K ∈ blockSet π) :
    marks K S = if Setoid.block ↑S ≤ π ∧ x ∈ K then 1 else 0 := by
  obtain ⟨a, ha⟩ := (mem_blockSet_iff _ _).mp hK
  rw [marks, Setoid.block_le_iff]
  congr 1
  exact propext ⟨fun ⟨_, h⟩ => ⟨fun i hi j hj => π.trans' (π.symm' ((ha i).mp (h hi)))
    ((ha j).mp (h hj)), h hx⟩, fun ⟨h, hk⟩ => ⟨⟨x, hx⟩, fun i hi =>
      (ha i).mpr (π.trans' ((ha x).mp hk) (h x hx i hi))⟩⟩

/-- Nonempty subsets of `L` have the indicated total mass. -/
theorem lawExp_marks {t : A → ℝ} (ht : ∀ i, t i ≠ 1) (L : Finset A) :
    lawExp (armMass t) (marks L) = (∏ i, (1 - t i)) * ((∏ i ∈ L, (1 - t i)⁻¹) - 1) := by
  have hc : ∑ S, (if S ⊆ L then armMass t S else 0) = ∏ i ∈ Lᶜ, (1 - t i) := by
    rw [← sum_ite_subset_prod_mul_prod_compl]
    refine Fintype.sum_bijective (compl : Finset A → Finset A) compl_involutive.bijective
      _ _ fun S => ?_
    simp only [Finset.compl_subset_compl, compl_compl, sub_sub_cancel, armMass, mul_comm]
  have he (S : Finset A) : armMass t S * marks L S =
      (if S ⊆ L then armMass t S else 0) - (if S = ∅ then armMass t ∅ else 0) := by
    rcases S.eq_empty_or_nonempty with rfl | hS <;> simp [marks, *]
  rw [lawExp_apply, sum_congr rfl fun S _ => he S, sum_sub_distrib, hc, Fintype.sum_ite_eq',
    mul_sub, mul_one, prod_inv_distrib, ← div_eq_mul_inv,
    ← prod_compl_mul_prod L (fun i => 1 - t i), mul_div_cancel_right₀ _
      (prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ht i).symm), prod_compl_mul_prod]
  rw [armMass_empty]

/-- A star refines `π` when it has no open arms or it marks exactly one block. -/
theorem lowerSum_starLaw (π : Setoid A) {t : A → ℝ} (ht : ∀ i, t i ≠ 1) :
    lowerSum π (starLaw t) =
      (∏ i, (1 - t i)) * (1 + ∑ L ∈ blockSet π, ((∏ i ∈ L, (1 - t i)⁻¹) - 1)) := by
  classical
  have he (S : Finset A) : (if Setoid.block ↑S ≤ π then armMass t S else 0) =
      (if S = ∅ then armMass t ∅ else 0) + ∑ L ∈ blockSet π, armMass t S * marks L S := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [marks, Setoid.block_empty]
    obtain ⟨L, ⟨hL, hxL⟩, -⟩ := existsUnique_mem_blockSet π x
    rw [sum_eq_single_of_mem L hL, marks_eq hx hL, ite_eq_right (ne_empty_of_mem hx)]
    · simp [hxL, mul_ite]
    · intro K hK hne
      have hxK : x ∉ K := fun h => hne (eq_of_mem_blockSet_of_mem hK hL h hxL)
      simp [marks_eq hx hK, hxK]
  rw [lowerSum_apply, lawProb_starLaw, mul_add, mul_one, mul_sum]
  simp only [Set.mem_Iic]
  refine (sum_congr rfl (fun S _ => he S)).trans ?_
  rw [sum_add_distrib, Fintype.sum_ite_eq']
  rw [sum_comm]
  simp only [← lawExp_marks ht, lawExp_apply, armMass_empty]

/-- Clearing the denominator recovers the unnormalized mass of a mark. -/
theorem lowerSum_mul_starPointedVal (π : Setoid A) (L : Finset A) {t : A → ℝ}
    (ht : ∀ i, t i ≠ 1) (hD : 1 + ∑ K ∈ blockSet π, ((∏ i ∈ K, (1 - t i)⁻¹) - 1) ≠ 0) :
    lowerSum π (starLaw t) * starPointedVal π L t = lawExp (armMass t) (marks L) := by
  rw [lowerSum_starLaw π ht, starPointedVal, mul_assoc, mul_div_cancel₀ _ hD, lawExp_marks ht]

end Percolation.BondPair
