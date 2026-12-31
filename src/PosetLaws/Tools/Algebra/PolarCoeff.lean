/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Combinatorics.OrderedPartitionSum
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Coefficients of power series as functions of finite sets

Mathlib-only tool. Let `F` be a power series in the variables `t_i`, `i ∈ ι`. A map `p : κ → ι`
assigns a variable to every element of `κ`; think of the elements over `i` as copies of `t_i`. For a
finite set `S ⊆ κ` let `t^S = ∏ x ∈ S, t_(p x) = ∏ i, t_i^(α_i)`. The *polar coefficient*
`F.polarCoeff p S` is `∏ i, α_i!` times the coefficient of `t^S` in `F`. For `p = id` it is the
coefficient of the squarefree monomial `∏ i ∈ S, t_i` (`polarCoeff_id`).

* **Leibniz' rule** (`polarCoeff_mul`): the polar coefficient of a product `F G` at `S` is the sum
  of `F_T G_(S \ T)` over all subsets `T` of `S`.
* **Composition** (`polarCoeff_subst`): let `a` be a series without constant term and
  `φ(z) = ∑ φ_k z^k`. Then the polar coefficient of `φ(a)` at `S` is
  `∑ π, |π|! φ_|π| ∏ B ∈ π, a_B`, the sum over the partitions `π` of `S`. For squarefree monomials
  this is `coeff_subst_squarefree`.
-/

@[expose] public section

open Finset Finpartition Nat

namespace MvPowerSeries

variable {ι κ R : Type*}

section Semiring

variable [CommSemiring R] (p : κ → ι)

/-- The exponent of the monomial `∏ x ∈ S, t_(p x)`. -/
noncomputable def exponentOf (S : Finset κ) : ι →₀ ℕ := ∑ x ∈ S, Finsupp.single (p x) 1

/-- The coefficient of `∏ x ∈ S, t_(p x) = ∏ i, t_i^(α_i)` in `F`, times `∏ i, α_i!`. -/
noncomputable def polarCoeff (S : Finset κ) (F : MvPowerSeries ι R) : R :=
  ((exponentOf p S).prod fun _ k => k !) * coeff (exponentOf p S) F

@[simp]
theorem exponentOf_empty : exponentOf p ∅ = 0 := sum_empty

@[simp]
theorem polarCoeff_empty (F : MvPowerSeries ι R) : polarCoeff p ∅ F = constantCoeff F := by
  simp [polarCoeff]

theorem polarCoeff_add (S : Finset κ) (F G : MvPowerSeries ι R) :
    polarCoeff p S (F + G) = polarCoeff p S F + polarCoeff p S G := by
  simp only [polarCoeff, map_add, mul_add]

theorem polarCoeff_smul (S : Finset κ) (c : R) (F : MvPowerSeries ι R) :
    polarCoeff p S (c • F) = c * polarCoeff p S F := by
  rw [polarCoeff, polarCoeff, coeff_smul, mul_left_comm]

variable [DecidableEq κ]

variable {p} in
theorem exponentOf_insert {S : Finset κ} {x : κ} (hx : x ∉ S) :
    exponentOf p (insert x S) = exponentOf p S + Finsupp.single (p x) 1 := by
  rw [exponentOf, sum_insert hx, add_comm, exponentOf]

variable {p} in
/-- One more element `x` stands for one more derivative with respect to `t_(p x)`. -/
theorem polarCoeff_insert {S : Finset κ} {x : κ} (hx : x ∉ S) (F : MvPowerSeries ι R) :
    polarCoeff p (insert x S) F = polarCoeff p S (pderiv (p x) F) := by
  classical
  have h : ((exponentOf p S + Finsupp.single (p x) 1).prod fun _ k => k !) =
      (exponentOf p S (p x) + 1) * (exponentOf p S).prod fun _ k => k ! := by
    set α := exponentOf p S
    have hu : α + Finsupp.single (p x) 1 = α.update (p x) (α (p x) + 1) := by
      ext i
      obtain rfl | hi := eq_or_ne i (p x)
      · simp
      · simp [hi, Finsupp.single_eq_of_ne hi]
    have h' := Finsupp.mul_prod_erase' α (p x) (fun _ k => k !) fun _ => rfl
    have h'' := Finsupp.mul_prod_erase' (α.update (p x) (α (p x) + 1)) (p x) (fun _ k => k !)
      fun _ => rfl
    rw [hu, ← h'', ← h', Finsupp.erase_update_eq_erase]
    simp [factorial_succ, mul_assoc]
  rw [polarCoeff, polarCoeff, exponentOf_insert hx, coeff_pderiv, h]
  push_cast
  ring

variable (S : Finset κ)

/-- **Leibniz' rule** for polar coefficients. -/
theorem polarCoeff_mul (F G : MvPowerSeries ι R) :
    polarCoeff p S (F * G) = ∑ T ∈ S.powerset, polarCoeff p T F * polarCoeff p (S \ T) G := by
  induction S using Finset.induction_on generalizing F G with
  | empty => simp
  | insert x S hx ih =>
    have h1 : ∀ T ∈ S.powerset, x ∉ T := fun T hT h => hx (mem_powerset.1 hT h)
    rw [polarCoeff_insert hx, Derivation.leibniz, polarCoeff_add, smul_eq_mul, smul_eq_mul, ih,
      mul_comm G, ih, sum_powerset_insert hx]
    congr 1
    · refine sum_congr rfl fun T hT => ?_
      rw [insert_sdiff_of_notMem _ (h1 T hT),
        polarCoeff_insert fun h => hx (mem_sdiff.1 h).1]
    · refine sum_congr rfl fun T hT => ?_
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hx, polarCoeff_insert (h1 T hT)]

theorem polarCoeff_one : polarCoeff p S (1 : MvPowerSeries ι R) = if S = ∅ then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 h
    rw [← insert_erase hx, polarCoeff_insert (notMem_erase x S), pderiv_one, polarCoeff, map_zero,
      mul_zero]

/-- Polar coefficients of a power: sums over the ordered partitions into `k` blocks. -/
theorem polarCoeff_pow {a : MvPowerSeries ι R} (ha : constantCoeff a = 0) (k : ℕ) :
    polarCoeff p S (a ^ k) = orderedSum (fun B => polarCoeff p B a) k S := by
  have h0 : (fun B => polarCoeff p B a) ∅ = 0 := by simp only [polarCoeff_empty, ha]
  induction k generalizing S with
  | zero => rw [_root_.pow_zero, polarCoeff_one, orderedSum_zero]
  | succ k ih =>
    simp only [_root_.pow_succ', polarCoeff_mul,
      orderedSum_succ (a := fun B => polarCoeff p B a) h0, ih]

end Semiring

section Ring

variable [CommRing R] (p : κ → ι)

theorem polarCoeff_neg (S : Finset κ) (F : MvPowerSeries ι R) :
    polarCoeff p S (-F) = -polarCoeff p S F := by
  simp only [polarCoeff, map_neg, mul_neg]

theorem polarCoeff_sub (S : Finset κ) (F G : MvPowerSeries ι R) :
    polarCoeff p S (F - G) = polarCoeff p S F - polarCoeff p S G := by
  simp only [polarCoeff, map_sub, mul_sub]

variable [DecidableEq κ] {A : Type*} [CommRing A] [Algebra A R]

/-- **Composition**: for a series `a` without constant term the polar coefficient of `φ(a)` at `S`
is `∑ π, |π|! φ_|π| ∏ B ∈ π, a_B`, the sum over the partitions `π` of `S`. -/
theorem polarCoeff_subst {a : MvPowerSeries ι R} (ha : constantCoeff a = 0) (φ : PowerSeries A)
    (S : Finset κ) : polarCoeff p S (φ.subst a) =
      weightedSum (fun k => (k ! : R) * algebraMap A R (φ.coeff k))
        (fun B => polarCoeff p B a) S := by
  have hzero : ∀ k, #S < k → polarCoeff p S (a ^ k) = 0 := fun k hk => by
    rw [polarCoeff_pow p S ha, orderedSum_of_card_lt _ hk]
  have h : polarCoeff p S (φ.subst a) =
      ∑ k ∈ range (#S + 1), algebraMap A R (φ.coeff k) * polarCoeff p S (a ^ k) := by
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero ha
    rw [polarCoeff, PowerSeries.coeff_subst hs,
      mul_finsum' _ _ (PowerSeries.coeff_subst_finite hs φ (exponentOf p S)),
      finsum_congr fun k => show _ = algebraMap A R (φ.coeff k) * polarCoeff p S (a ^ k) by
        rw [Algebra.smul_def, polarCoeff, mul_left_comm]]
    refine finsum_eq_finsetSum_of_support_subset _ fun k hk => ?_
    rw [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    by_contra hk'
    exact hk (mul_eq_zero_of_right _ (hzero k (not_le.1 hk')))
  rw [h]
  simp only [polarCoeff_pow p S ha, orderedSum, weightedSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun π _ => ?_
  simp only [← mul_assoc]
  rw [← sum_mul, sum_eq_single_of_mem #π.parts
    (mem_range.2 (Nat.lt_succ_of_le π.card_parts_le_card)) fun k _ hk => by
      rw [ite_eq_right hk.symm, mul_zero], ite_eq_left rfl, mul_comm (algebraMap A R _)]

omit [DecidableEq κ] in
/-- For `p = id` the polar coefficient is the coefficient of the squarefree monomial `∏ i ∈ S, t_i`.
-/
theorem polarCoeff_id (S : Finset ι) (F : MvPowerSeries ι R) :
    polarCoeff id S F = coeff (∑ i ∈ S, Finsupp.single i 1) F := by
  classical
  rw [polarCoeff, exponentOf, Finsupp.prod, prod_eq_one fun i _ => ?_, cast_one, one_mul]
  · rfl
  · rw [_root_.sum_apply]
    simp only [id, Finsupp.single_apply, sum_ite_eq]
    split_ifs <;> rfl

/-- **Squarefree coefficients of a composition**: for a series `a` without constant term the
coefficient of `∏ i ∈ S, t_i` in `φ(a)` is `∑ π, |π|! φ_|π| ∏ B ∈ π, a_B`, where `π` runs through
the partitions of `S`, and `a_B` is the coefficient of `∏ i ∈ B, t_i` in `a`. -/
theorem coeff_subst_squarefree [DecidableEq ι] {a : MvPowerSeries ι R} (ha : constantCoeff a = 0)
    (φ : PowerSeries A) (S : Finset ι) :
    coeff (∑ i ∈ S, Finsupp.single i 1) (φ.subst a) = ∑ π : Finpartition S,
      ((#π.parts)! : R) * algebraMap A R (φ.coeff #π.parts) *
        ∏ B ∈ π.parts, coeff (∑ i ∈ B, Finsupp.single i 1) a := by
  simp only [← polarCoeff_id, polarCoeff_subst id ha, weightedSum]

end Ring

end MvPowerSeries
