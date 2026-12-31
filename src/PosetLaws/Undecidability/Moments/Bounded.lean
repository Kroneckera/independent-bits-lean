/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Extension
public import PosetLaws.Laws.Reading
public import PosetLaws.Undecidability.Moments.Basic

/-!
# Bounded moment vectors are upper masses of finite image laws

The bounded moment vectors are the up-set transforms of the finite image laws on the cube
(GUIDE.md §10.3): `C_n = Ind_n = J F(B_n)`.

Statements in words: the upper mass `J ν` of a law `ν` on `Cube n` is `S ↦ ν{v ≥ S}`
(`Cube.upperMass`); its Möbius transform `Cube.mobius` (an integer linear map in the moments)
recovers the law (`Cube.mobius_upperMass`). The upper mass of the law of a monotone reading `F`
is the moment vector of the indicators of the coordinates of `F` (`upperMass_readingLaw`), so the
upper masses of finite image laws are moment vectors of increasing indicators
(`upperMass_mem_indicatorMomentSet`). Conversely, sampling each bounded function by an increasing
bit on fresh independent coordinates (`exists_sample_family`) writes every bounded moment vector
as the upper mass of a finite image law (`exists_upperMass_eq_of_mem_boundedMomentSet`), so the
bounded and the indicator moment sets agree (`boundedMomentSet_eq_indicatorMomentSet`).
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube PosetLaws.Laws

variable {n : ℕ}

/-! ### Upper masses and the Möbius transform -/

/-- The upper mass `J ν`: the mass `ν{v ≥ S}` of the principal up-set of `S`. -/
def Cube.upperMass (ν : Cube n → ℝ) (S : Cube n) : ℝ :=
  ∑ v, if S ≤ v then ν v else 0

/-- The Möbius coefficient of the Boolean lattice: `(-1)^{|y \ v|}` if `v ≤ y`, else `0`, written
as a product over the coordinates. -/
def Cube.mobiusCoeff (v y : Cube n) : ℤ :=
  ∏ i, if v i then (if y i then 1 else 0) else (if y i then -1 else 1)

/-- The Möbius transform `v ↦ ∑_y μ(v, y) k_y`, inverse to the upper mass. -/
def Cube.mobius (k : Cube n → ℝ) (v : Cube n) : ℝ :=
  ∑ y, (Cube.mobiusCoeff v y : ℝ) * k y

/-- The indicator of `S ≤ y` is the product of the coordinatewise indicators. -/
theorem Cube.ite_le_eq_prod (S y : Cube n) :
    (if S ≤ y then (1 : ℝ) else 0) = ∏ i, if S i ≤ y i then (1 : ℝ) else 0 := by
  rw [Finset.prod_boole]
  simp [Pi.le_def]

/-- The indicator of `S ≤ y` is the product of the bit indicators, for the reading laws. -/
theorem Cube.ite_le_eq_prod_bitInd (S y : Cube n) :
    (if S ≤ y then (1 : ℝ) else 0) = ∏ i, if S i then bitInd (y i) else 1 := by
  rw [Cube.ite_le_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have key : ∀ a b : Bool, (if a then bitInd b else (1 : ℝ)) = if a ≤ b then 1 else 0 := by
    intro a b
    cases a <;> cases b <;> simp [bitInd]
  exact (key _ _).symm

/-- One coordinate of the Möbius sum: the two-point sum of the signed coefficients. -/
private theorem mobius_bool_sum (a c : Bool) :
    ∑ b : Bool, ((if a then (if b then 1 else 0) else (if b then -1 else 1) : ℤ) : ℝ)
      * (if b ≤ c then (1 : ℝ) else 0) = if a = c then 1 else 0 := by
  cases a <;> cases c <;> norm_num [Fintype.sum_bool]

/-- The Möbius kernel against an indicator of an up-set is the Kronecker delta. -/
theorem Cube.sum_mobiusCoeff_mul_ite_le (v w : Cube n) :
    ∑ y, (Cube.mobiusCoeff v y : ℝ) * (if y ≤ w then (1 : ℝ) else 0)
      = if v = w then 1 else 0 := by
  have h1 : ∀ y : Cube n, (Cube.mobiusCoeff v y : ℝ) * (if y ≤ w then (1 : ℝ) else 0)
      = ∏ i, (((if v i then (if y i then 1 else 0) else (if y i then -1 else 1) : ℤ) : ℝ)
          * (if y i ≤ w i then (1 : ℝ) else 0)) := by
    intro y
    rw [Cube.ite_le_eq_prod, Cube.mobiusCoeff, Int.cast_prod, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun y _ => h1 y,
    ← Fintype.prod_sum (fun i b => ((if v i then (if b then 1 else 0) else
      (if b then -1 else 1) : ℤ) : ℝ) * (if b ≤ w i then (1 : ℝ) else 0))]
  simp only [mobius_bool_sum]
  simp [Finset.prod_boole, funext_iff]

/-- **Möbius inversion** on the Boolean cube. -/
theorem Cube.mobius_upperMass (ν : Cube n → ℝ) : Cube.mobius (Cube.upperMass ν) = ν := by
  funext v
  unfold Cube.mobius Cube.upperMass
  calc ∑ y, (Cube.mobiusCoeff v y : ℝ) * ∑ w, (if y ≤ w then ν w else 0)
      = ∑ y, ∑ w, ν w * ((Cube.mobiusCoeff v y : ℝ) * (if y ≤ w then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    _ = ∑ w, ∑ y, ν w * ((Cube.mobiusCoeff v y : ℝ) * (if y ≤ w then (1 : ℝ) else 0)) :=
        Finset.sum_comm
    _ = ∑ w, ν w * ∑ y, (Cube.mobiusCoeff v y : ℝ) * (if y ≤ w then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]
    _ = ∑ w, ν w * (if v = w then 1 else 0) :=
        Finset.sum_congr rfl fun w _ => by rw [Cube.sum_mobiusCoeff_mul_ite_le]
    _ = ν v := by simp [mul_ite]

/-! ### Laws of monotone readings -/

/-- The upper mass of the law of a reading `F` is the moment vector of the indicators of the
coordinates of `F`. -/
theorem upperMass_readingLaw {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ)
    (F : (ι → Bool) → Cube n) :
    Cube.upperMass (readingLaw q F) = momentOf q fun i w => bitInd (F w i) := by
  funext S
  unfold Cube.upperMass
  have h : ∀ v : Cube n, (if S ≤ v then readingLaw q F v else 0)
      = readingLaw q F v * (if S ≤ v then (1 : ℝ) else 0) := fun v => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun v _ => h v,
    sum_readingLaw_mul q F (fun v => if S ≤ v then (1 : ℝ) else 0)]
  unfold momentOf
  exact bernExp_congr q fun x => Cube.ite_le_eq_prod_bitInd S (F x)

/-- The upper mass of a finite image law is a moment vector of increasing indicators. -/
theorem upperMass_mem_indicatorMomentSet {ν : Cube n → ℝ}
    (hν : ν ∈ finiteImageLaws (Cube n)) :
    Cube.upperMass ν ∈ indicatorMomentSet n := by
  obtain ⟨N, p, F, hp, hF, rfl⟩ := exists_fullSupport_reading hν
  rw [upperMass_readingLaw]
  refine momentOf_mem_momentSetIn hp.isBias (fun i x y hxy => monotone_bitInd (hF hxy i))
    fun i x => ?_
  unfold bitInd
  split_ifs <;> simp

/-- **Sampling**: every bounded moment vector is the upper mass of a finite image law. -/
theorem exists_upperMass_eq_of_mem_boundedMomentSet {k : Cube n → ℝ}
    (hk : k ∈ boundedMomentSet n) :
    ∃ ν ∈ finiteImageLaws (Cube n), Cube.upperMass ν = k := by
  obtain ⟨N, p, f, hf, h01, rfl⟩ := hk
  obtain ⟨κ, q, B, hq, hB, hE⟩ := exists_sample_family (p := fun j => (p j : ℝ)) hf
    fun i x => h01 i x
  have hpq : IsBias (Sum.elim (fun j => (p j : ℝ)) q) :=
    fun j => j.casesOn (fun j => (p j).prop) fun j => ⟨(hq j).1.le, (hq j).2.le⟩
  refine ⟨readingLaw (Sum.elim (fun j => (p j : ℝ)) q) fun w i => B i w,
    readingLaw_mem_finiteImageLaws hpq fun w w' h i => hB i h, ?_⟩
  rw [upperMass_readingLaw, momentVec_eq_momentOf]
  funext S
  have h := hE (univ.filter fun i => S i = true)
  simp only [prod_filter] at h
  exact h

/-- **`C_n = Ind_n`**: the bounded moment vectors are the moment vectors of increasing
indicators. -/
theorem boundedMomentSet_eq_indicatorMomentSet :
    boundedMomentSet n = indicatorMomentSet n := by
  refine subset_antisymm (fun k hk => ?_) indicatorMomentSet_subset_boundedMomentSet
  obtain ⟨ν, hν, rfl⟩ := exists_upperMass_eq_of_mem_boundedMomentSet hk
  exact upperMass_mem_indicatorMomentSet hν

end PosetLaws.Undecidability
