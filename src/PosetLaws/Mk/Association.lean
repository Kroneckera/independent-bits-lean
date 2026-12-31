/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Association
public import PosetLaws.Mk.Gladkov

/-!
# Associated laws on the star, and the permutation law

* **Harris sees the cuts** (`Mk.isAssociated_iff_cuts`): a law on the star `Mₖ` is associated if
  and only if for every set `S` of colors the mass of `S` times the mass of the other colors is at
  most the product of the masses of the two poles.
* Put three letters at random into three envelopes. The set of the letters that go to the right
  address is a random point of the star `M₃`, with the *permutation law* `(1/3; 1/6, 1/6, 1/6; 1/6)`
  (`permutationLaw`, `permutationLaw_eq_card`). It is associated (`isAssociated_permutationLaw`),
  but it is not the law of an increasing map of independent bits, and not even a limit of such laws
  (`permutationLaw_notMem_closure`), by Gladkov's inequality.

Source: *Monotone Functions of Independent Bits*, the chapter on the laws that independent bits
produce.
-/

@[expose] public section

open Finset PosetLaws.Laws

namespace PosetLaws.Mk

variable {k : ℕ}

/-- The up-set of the star that consists of the top and of the colors in `S`. -/
def upperOf (S : Finset (Fin k)) : Finset (Mk k) :=
  univ.filter fun v => v = .top ∨ ∃ i ∈ S, v = .atom i

/-- The top lies in `upperOf S`. -/
@[simp]
theorem top_mem_upperOf (S : Finset (Fin k)) : (.top : Mk k) ∈ upperOf S := by
  simp [upperOf]

/-- The bottom does not lie in `upperOf S`. -/
@[simp]
theorem bot_notMem_upperOf (S : Finset (Fin k)) : (.bot : Mk k) ∉ upperOf S := by
  simp [upperOf]

/-- The colors in `upperOf S` are those of `S`. -/
@[simp]
theorem atom_mem_upperOf {S : Finset (Fin k)} {i : Fin k} :
    (.atom i : Mk k) ∈ upperOf S ↔ i ∈ S := by
  simp [upperOf]

/-- `upperOf S` is an up-set. -/
theorem isUpperSet_upperOf (S : Finset (Fin k)) :
    IsUpperSet (upperOf S : Set (Mk k)) := by
  rintro v w (rfl | rfl | rfl) hv
  · exact absurd hv (by simp)
  · simp
  · exact hv

/-- An up-set of the star is empty, or everything, or `upperOf S` for a set `S` of colors. -/
theorem eq_upperOf_of_isUpperSet {U : Finset (Mk k)}
    (hU : IsUpperSet (U : Set (Mk k))) : U = ∅ ∨ U = univ ∨ ∃ S, U = upperOf S := by
  by_cases h0 : (.bot : Mk k) ∈ U
  · exact Or.inr (Or.inl (eq_univ_of_forall fun v => hU (Or.inl rfl) h0))
  · rcases U.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · exact Or.inl h
    · have htop : (.top : Mk k) ∈ U := hU (Or.inr (Or.inl rfl)) hv
      refine Or.inr (Or.inr ⟨univ.filter fun i => .atom i ∈ U, ?_⟩)
      ext w
      cases w <;> simp [h0, htop]

/-- The mass of `upperOf S`. -/
theorem sum_upperOf (ν : Mk k → ℝ) (S : Finset (Fin k)) :
    ∑ v ∈ upperOf S, ν v = ∑ i ∈ S, ν (.atom i) + ν .top := by
  rw [← sum_ite_mem_eq, sum_univ_mk]
  simp

/-- **Harris sees the cuts**: a law on the star is associated if and only if for every set `S` of
colors the product of the masses of `S` and of its complement is at most `o w`. -/
theorem isAssociated_iff_cuts {ν : Mk k → ℝ} (hν : ν ∈ simplex (Mk k)) :
    IsAssociated ν ↔ ∀ S : Finset (Fin k),
      (∑ i ∈ S, ν (.atom i)) * ∑ i ∈ Sᶜ, ν (.atom i) ≤ ν .bot * ν .top := by
  have h1 : ν .bot + ∑ i, ν (.atom i) + ν .top = 1 := (sum_univ_mk ν).symm.trans hν.2
  have hinter : ∀ S T : Finset (Fin k), upperOf S ∩ upperOf T = upperOf (S ∩ T) := fun S T => by
    ext v
    cases v <;> simp
  have hm : ∀ S : Finset (Fin k), 0 ≤ ∑ i ∈ S, ν (.atom i) := fun S => sum_nonneg fun i _ => hν.1 _
  constructor
  · intro h S
    have hc := h (isUpperSet_upperOf S) (isUpperSet_upperOf Sᶜ)
    rw [setCov, hinter, inter_compl, sum_upperOf, sum_upperOf, sum_upperOf, sum_empty] at hc
    rw [← sum_add_sum_compl S] at h1
    have hbot : ν .bot = 1 - (∑ i ∈ S, ν (.atom i) + ∑ i ∈ Sᶜ, ν (.atom i)) - ν .top := by
      linarith
    rw [hbot]
    linarith
  · intro h U V hU hV
    have huniv : ∀ W : Finset (Mk k), setCov ν W univ = 0 := fun W => by
      rw [setCov, inter_univ, hν.2, mul_one, sub_self]
    have hempty : ∀ W : Finset (Mk k), setCov ν W ∅ = 0 := fun W => by simp [setCov]
    rcases eq_upperOf_of_isUpperSet hU with rfl | rfl | ⟨S, rfl⟩
    · exact ((setCov_comm _ _ _).trans (hempty V)).ge
    · exact ((setCov_comm _ _ _).trans (huniv V)).ge
    rcases eq_upperOf_of_isUpperSet hV with rfl | rfl | ⟨T, rfl⟩
    · exact (hempty _).ge
    · exact (huniv _).ge
    -- the colors only in `S`, only in `T`, in both, in none
    rw [setCov, hinter, sum_upperOf, sum_upperOf, sum_upperOf]
    have hS := sum_inter_add_sum_sdiff S T fun i => ν (.atom i)
    have hT := sum_inter_add_sum_sdiff T S fun i => ν (.atom i)
    have hS' := sum_add_sum_compl S fun i => ν (.atom i)
    have hSc : ∑ i ∈ T \ S, ν (.atom i) ≤ ∑ i ∈ Sᶜ, ν (.atom i) :=
      sum_le_sum_of_subset_of_nonneg (fun i hi => by simpa using (mem_sdiff.1 hi).2)
        fun i _ _ => hν.1 _
    have hcut := h S
    rw [inter_comm T S] at hT
    set a := ∑ i ∈ S \ T, ν (.atom i)
    set b := ∑ i ∈ T \ S, ν (.atom i)
    set c := ∑ i ∈ S ∩ T, ν (.atom i)
    have hab : a * b ≤ ν .bot * ν .top := by
      refine le_trans (mul_le_mul ?_ hSc (hm _) (hm _)) hcut
      linarith [hm (S ∩ T)]
    have hrest : 0 ≤ (ν .top + c) * (∑ i ∈ Sᶜ, ν (.atom i) - b) + c * ν .bot :=
      add_nonneg (mul_nonneg (add_nonneg (hν.1 _) (hm _)) (sub_nonneg.2 hSc))
        (mul_nonneg (hm _) (hν.1 _))
    have hbot : ν .bot = 1 - (c + a + ∑ i ∈ Sᶜ, ν (.atom i)) - ν .top := by linarith
    rw [← hS, ← hT]
    rw [hbot] at hab hrest
    linarith

end PosetLaws.Mk

namespace PosetLaws.Laws

/-- The **permutation law** on the star `M₃`: the law of the set of the fixed points of a random
permutation of three letters. The bottom has mass `1/3`, the three colors and the top have
mass `1/6`. -/
noncomputable def permutationLaw : Mk 3 → ℝ
  | .bot => 1 / 3
  | .atom _ => 1 / 6
  | .top => 1 / 6

/-- The set of letters that a point of the star `M₃` stands for. -/
def letters : Mk 3 → Finset (Fin 3)
  | .bot => ∅
  | .atom i => {i}
  | .top => univ

/-- The permutation law is the law of the set of the fixed points of a random permutation of three
letters. -/
theorem permutationLaw_eq_card (v : Mk 3) : permutationLaw v =
    #{σ : Equiv.Perm (Fin 3) | univ.filter (fun i => σ i = i) = letters v} /
      Fintype.card (Equiv.Perm (Fin 3)) := by
  have h : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  have h0 : #{σ : Equiv.Perm (Fin 3) | univ.filter (fun i => σ i = i) = letters .bot} = 2 := by
    decide
  have h1 : ∀ i, #{σ : Equiv.Perm (Fin 3) | univ.filter (fun i => σ i = i) =
      letters (.atom i)} = 1 := by decide
  have h2 : #{σ : Equiv.Perm (Fin 3) | univ.filter (fun i => σ i = i) = letters .top} = 1 := by
    decide
  rw [h]
  cases v
  · rw [h0]; norm_num [permutationLaw]
  · rw [h1]; norm_num [permutationLaw]
  · rw [h2]; norm_num [permutationLaw]

/-- The permutation law is a probability vector. -/
theorem permutationLaw_mem_simplex : permutationLaw ∈ simplex (Mk 3) := by
  refine ⟨fun v => by cases v <;> norm_num [permutationLaw], ?_⟩
  rw [Mk.sum_Mk3]
  norm_num [permutationLaw]

/-- The permutation law is associated. -/
theorem isAssociated_permutationLaw : IsAssociated permutationLaw := by
  rw [Mk.isAssociated_iff_cuts permutationLaw_mem_simplex]
  intro S
  simp only [permutationLaw, sum_const, nsmul_eq_mul]
  have h : #S + #Sᶜ = 3 := by rw [card_add_card_compl, Fintype.card_fin]
  obtain ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ : (#S = 0 ∧ #Sᶜ = 3) ∨ (#S = 1 ∧ #Sᶜ = 2) ∨
      (#S = 2 ∧ #Sᶜ = 1) ∨ (#S = 3 ∧ #Sᶜ = 0) := by omega
  all_goals rw [h0, h1]; norm_num

/-- **No coins produce the permutation law**, not even in the limit. -/
theorem permutationLaw_notMem_closure : permutationLaw ∉ closure (finiteImageLaws (Mk 3)) := by
  intro h
  have hH := Mk.H_nonneg_of_mem_closure h
  rw [Mk.H, Mk.e_two_three] at hH
  norm_num [permutationLaw] at hH

end PosetLaws.Laws
