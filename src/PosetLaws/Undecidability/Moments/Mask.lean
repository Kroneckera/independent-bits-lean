/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Moments.Gadgets
public import BernoulliCube.Product

/-!
# Realizing bounded moments through masks

Every moment vector of increasing functions with values in `(0, 1]` is read off exactly by the
mask correction (GUIDE.md §10.6).

Statement in words (`exists_mask`): for increasing `f₁, …, f_d` with values in `(0, 1]`, let
`ρ` be half their minimum and add fresh independent mask bits `zᵢ` of bias `ρ`. Put
`Gᵢ = 1/ρ`, `Fᵢ = 1` on a hit and `Gᵢ = 0`, `Fᵢ = (fᵢ - ρ)/(1 - ρ)` otherwise; these are
increasing and nonnegative. Then `g_i = h_i = 1`, `u_S = E ∏_{i ∈ S} fᵢ` (conditional
independence of the masks) and every `D_{i,A} = 0`, because `T_i = G_i` is independent of the
`U_j`, `j ≠ i`.
-/

@[expose] public section

namespace PosetLaws.Undecidability

open Finset BernoulliCube

variable {d : ℕ}

/-- A constant `ρ ∈ (0, 1)` strictly below every value of a finite family in `(0, 1]`. -/
theorem exists_mask_level {N d : ℕ} {f : Fin d → (Fin N → Bool) → ℝ}
    (hV : ∀ i x, f i x ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ i x, ρ < f i x := by
  obtain ⟨o, ho⟩ := Finite.exists_min (fun o : Option (Fin d × (Fin N → Bool)) =>
    o.elim (1 : ℝ) fun ix => f ix.1 ix.2)
  have hpos : 0 < o.elim (1 : ℝ) fun ix => f ix.1 ix.2 := by
    cases o with
    | none => norm_num
    | some ix => exact (hV ix.1 ix.2).1
  obtain ⟨m, hm0, hm1, hmle⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ i x, m ≤ f i x :=
    ⟨_, hpos, ho none, fun i x => ho (some (i, x))⟩
  exact ⟨m / 2, half_pos hm0, by linarith, fun i x => by linarith [hmle i x]⟩

section MaskCoordinates

variable {N : ℕ} {ρ : ℝ}

/-- The mask coordinate `Fᵢ`: `1` when the mask bit `zᵢ` is set, else `(fᵢ - ρ) / (1 - ρ)`. -/
noncomputable def maskF (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (i : Fin d)
    (x : Fin N ⊕ Fin d → Bool) : ℝ :=
  if x (Sum.inr i) then 1 else (f (fun j => x (Sum.inl j)) - ρ) / (1 - ρ)

/-- The mask coordinate `Gᵢ`: `1 / ρ` when the mask bit `zᵢ` is set, else `0`. -/
noncomputable def maskG (N : ℕ) (ρ : ℝ) (i : Fin d) (x : Fin N ⊕ Fin d → Bool) : ℝ :=
  if x (Sum.inr i) then 1 / ρ else 0

/-- `Fᵢ` is increasing when `fᵢ` is increasing with values at most one. -/
theorem monotone_maskF (hρ1 : ρ < 1) {f : (Fin N → Bool) → ℝ} (hf : Monotone f)
    (hf1 : ∀ x, f x ≤ 1) (i : Fin d) : Monotone (maskF ρ f i) := by
  have h1 : 0 < 1 - ρ := sub_pos.2 hρ1
  intro x y hxy
  have hi : x (Sum.inr i) ≤ y (Sum.inr i) := hxy (Sum.inr i)
  have hdiv : (f (fun j => x (Sum.inl j)) - ρ) / (1 - ρ) ≤
      (f (fun j => y (Sum.inl j)) - ρ) / (1 - ρ) :=
    div_le_div_of_nonneg_right (sub_le_sub_right (hf fun j => hxy (Sum.inl j)) ρ) h1.le
  have hdiv1 : (f (fun j => x (Sum.inl j)) - ρ) / (1 - ρ) ≤ 1 :=
    (div_le_one h1).2 (by linarith [hf1 (fun j => x (Sum.inl j))])
  unfold maskF
  rcases Bool.eq_false_or_eq_true (x (Sum.inr i)) with hx | hx <;>
    rcases Bool.eq_false_or_eq_true (y (Sum.inr i)) with hy | hy <;>
    simp only [hx, hy, ite_true, ite_false, Bool.false_eq_true] at hi ⊢ <;>
    first | exact hdiv | exact hdiv1 | exact le_rfl | (exfalso; revert hi; decide)

/-- `Gᵢ` is increasing. -/
theorem monotone_maskG (hρ0 : 0 < ρ) (i : Fin d) : Monotone (maskG N ρ i) := by
  intro x y hxy
  have hi : x (Sum.inr i) ≤ y (Sum.inr i) := hxy (Sum.inr i)
  have h1 : 0 ≤ 1 / ρ := one_div_nonneg.2 hρ0.le
  unfold maskG
  rcases Bool.eq_false_or_eq_true (x (Sum.inr i)) with hx | hx <;>
    rcases Bool.eq_false_or_eq_true (y (Sum.inr i)) with hy | hy <;>
    simp only [hx, hy, ite_true, ite_false, Bool.false_eq_true] at hi ⊢ <;>
    first | exact le_rfl | exact h1 | (exfalso; revert hi; decide)

/-- `Fᵢ` is nonnegative when `fᵢ ≥ ρ`. -/
theorem maskF_nonneg (hρ1 : ρ < 1) {f : (Fin N → Bool) → ℝ} (hfρ : ∀ y, ρ ≤ f y) (i : Fin d)
    (x : Fin N ⊕ Fin d → Bool) : 0 ≤ maskF ρ f i x := by
  unfold maskF
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (sub_nonneg.2 (hfρ _)) (sub_pos.2 hρ1).le

/-- `Gᵢ` is nonnegative. -/
theorem maskG_nonneg (hρ0 : 0 < ρ) (i : Fin d) (x : Fin N ⊕ Fin d → Bool) :
    0 ≤ maskG N ρ i x := by
  unfold maskG
  split_ifs
  · exact one_div_nonneg.2 hρ0.le
  · exact le_rfl

end MaskCoordinates

/-- The moment of a block `F_A G_B` under the mask cube is the expectation of the product of
the `fᵢ` over `A \ B`: the mask makes `Fᵢ Gᵢ` give `1`, and `Fᵢ` alone give `fᵢ`. -/
theorem momentOf_mask_pairBlock {N : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (p : Fin N → ℝ)
    (f : Fin d → (Fin N → Bool) → ℝ) (A B : Finset (Fin d)) :
    momentOf (Sum.elim p fun _ => ρ)
        (Fin.append (fun i => maskF ρ (f i) i) (fun i => maskG N ρ i)) (pairBlock A B) =
      bernExp p fun x => ∏ i ∈ A \ B, f i x := by
  have h1 : (1 - ρ) ≠ 0 := (sub_pos.2 hρ1).ne'
  have hρne : ρ ≠ 0 := hρ0.ne'
  have ite_prod : ∀ (T : Finset (Fin d)) (g : Fin d → ℝ),
      ∏ i ∈ T, g i = ∏ i, if i ∈ T then g i else 1 := by
    intro T g
    rw [prod_ite_mem, univ_inter]
  rw [momentOf_append_pairBlock, bernExp_sumElim]
  refine congrArg (bernExp p) (funext fun x => ?_)
  let g : Fin d → Bool → ℝ := fun i b =>
    (if i ∈ A then (if b then 1 else (f i x - ρ) / (1 - ρ)) else 1) *
      (if i ∈ B then (if b then 1 / ρ else 0) else 1)
  have hfun : ∀ z : Fin d → Bool,
      (∏ i ∈ A, maskF ρ (f i) i (Sum.elim x z)) * ∏ i ∈ B, maskG N ρ i (Sum.elim x z) =
        ∏ i, g i (z i) := by
    intro z
    rw [ite_prod A, ite_prod B, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [g, maskF, maskG, Sum.elim_inl, Sum.elim_inr]
    rfl
  refine (bernExp_congr _ fun z => hfun z).trans ?_
  refine (bernExp_prod_apply (fun _ => ρ) g).trans ?_
  rw [ite_prod (A \ B)]
  refine prod_congr rfl fun i _ => ?_
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [g, hA, hB, hρne]
  field_simp
  ring

/-- **The mask.** Every moment vector of increasing functions with values in `(0, 1]` is the
`u` of a moment vector on `2d` functions with `h = 1` and vanishing replacement costs. -/
theorem exists_mask {v : Cube d → ℝ} (hv : v ∈ momentSetIn (Set.Ioc 0 1) d) :
    ∃ K ∈ momentSet (d + d), (∀ i, hK K i = 1) ∧ (∀ S : Cube d, uK K S.toFinset = v S) ∧
      ∀ i A, i ∉ A → DK K i A = 0 := by
  obtain ⟨N, p, f, hf, hV, rfl⟩ := hv
  obtain ⟨ρ, hρ0, hρ1, hρf⟩ := exists_mask_level hV
  set F : Fin d → (Fin N ⊕ Fin d → Bool) → ℝ := fun i => maskF ρ (f i) i
  set G : Fin d → (Fin N ⊕ Fin d → Bool) → ℝ := fun i => maskG N ρ i
  have hq : IsBias (ι := Fin N ⊕ Fin d)
      (Sum.elim (fun j => (p j : ℝ)) fun _ : Fin d => ρ) := by
    intro k
    cases k with
    | inl j => exact (p j).prop
    | inr _ => exact ⟨hρ0.le, hρ1.le⟩
  have hmon : ∀ k : Fin (d + d), Monotone (Fin.append F G k) := by
    intro k
    induction k using Fin.addCases with
    | left i => rw [Fin.append_left]; exact monotone_maskF hρ1 (hf i) (fun y => (hV i y).2) i
    | right i => rw [Fin.append_right]; exact monotone_maskG hρ0 i
  have hnn : ∀ (k : Fin (d + d)) (x : Fin N ⊕ Fin d → Bool),
      (0 : ℝ) ≤ Fin.append F G k x := by
    intro k x
    induction k using Fin.addCases with
    | left i => rw [Fin.append_left]; exact maskF_nonneg hρ1 (fun y => (hρf i y).le) i x
    | right i => rw [Fin.append_right]; exact maskG_nonneg hρ0 i x
  obtain ⟨K, hKdef⟩ : ∃ K : Cube (d + d) → ℝ,
      K = momentOf (Sum.elim (fun j => (p j : ℝ)) fun _ : Fin d => ρ) (Fin.append F G) :=
    ⟨_, rfl⟩
  have hblock : ∀ A B : Finset (Fin d), K (pairBlock A B) =
      bernExp (fun j => (p j : ℝ)) fun x => ∏ i ∈ A \ B, f i x := fun A B => by
    rw [hKdef]
    exact momentOf_mask_pairBlock hρ0 hρ1 _ f A B
  have hgK : ∀ i, gK K i = 1 := fun i => by
    rw [gK, hblock]; simp [bernExp_const]
  have hhK : ∀ i, hK K i = 1 := fun i => by
    rw [hK, hblock]; simp [bernExp_const]
  have huK : ∀ T : Finset (Fin d),
      uK K T = bernExp (fun j => (p j : ℝ)) fun x => ∏ i ∈ T, f i x := fun T => by
    simp only [uK, hgK, hhK, div_one, prod_const_one, mul_one]
    rw [hblock]; simp
  refine ⟨K, ?_, fun i => hhK i, fun S => ?_, fun i A hi => ?_⟩
  · rw [hKdef]
    exact momentOf_mem_momentSetIn hq hmon fun k x => hnn k x
  · rw [huK, momentVec_eq_momentOf, momentOf_eq_bernExp_prod_toFinset]
  · have hsd : insert i A \ {i} = A := by
      rw [insert_sdiff_of_mem _ (mem_singleton_self i), sdiff_singleton_eq_erase,
        erase_eq_of_notMem hi]
    unfold DK
    simp only [hhK, hgK, div_one, prod_const_one, mul_one]
    rw [hblock, hsd, huK, sub_self]

end PosetLaws.Undecidability
