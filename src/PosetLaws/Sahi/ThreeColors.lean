/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.M3.ThreeEvents
public import PosetLaws.Sahi.Tilt

/-!
# Sahi's inequality on the star with three colors

Let `ν` be the law of an increasing map of independent bits into the star `M₃`, or a limit of such
laws, with the masses `o` and `w` at the poles and `m = max(o, w)`. Statements in words:
* for the three up-sets `Tᵢ` that consist of the top and the two colors other than `i`,
  `E₃(T₀, T₁, T₂) = (1 + o) H - e₃ ≥ (1 + o - m) H ≥ 0` (`sahiThree_avoid`,
  `mul_H_le_sahiThree_avoid`, `mul_H_nonneg`);
* `E₃(A, B, C) ≥ 0` for all up-sets `A, B, C` of `M₃`
  (`sahiThree_indicator_nonneg_of_mem_closure`).

For arbitrary increasing events of independent bits: if it is at least as likely that all three
occur as that at most one occurs, then `E₃(A₁, A₂, A₃) ≥ 0`
(`sahiThree_indicator_nonneg_of_bernProb_le`).

The proofs rest on the theorem on five values (`closure_finiteImageLaws_three`).
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on three functions.
-/

@[expose] public section

namespace PosetLaws.Sahi

open Finset BernoulliCube PosetLaws.Laws

/-- The up-set of `M₃` that consists of the top and the two colors other than `i`. For three towns
it says that town `i` is connected to another town. -/
def avoid (i : Fin 3) : Set (Mk 3) := {.bot, .atom i}ᶜ

/-- **The up-sets with two colors**: `E₃(Tᵢ, Tⱼ, Tₗ) = (1 + o) H - e₃` for the three different
colors `i, j, l`, for every mass vector of total mass one. -/
theorem sahiThree_avoid {ν : Mk 3 → ℝ} (h1 : ∑ v, ν v = 1) {i j l : Fin 3} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) :
    sahiThree ν ((avoid i).indicator 1) ((avoid j).indicator 1) ((avoid l).indicator 1) =
      (1 + ν .bot) * Mk.H ν - Mk.e 3 ν := by
  rw [Mk.sum_Mk3] at h1
  rw [Mk.H, Mk.e_two_three, Mk.e_three_three]
  have key : sahiThree ν ((avoid 0).indicator 1) ((avoid 1).indicator 1) ((avoid 2).indicator 1) =
      (1 + ν .bot) * (ν .bot * ν .top - (ν (.atom 0) * ν (.atom 1) + ν (.atom 0) * ν (.atom 2) +
        ν (.atom 1) * ν (.atom 2))) - ν (.atom 0) * ν (.atom 1) * ν (.atom 2) := by
    simp only [sahiThree, mean, Mk.sum_Mk3, avoid, Pi.mul_apply, Set.indicator_apply]
    simp only [Fin.isValue, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      reduceCtorEq, or_false, not_true_eq_false, ↓reduceIte, mul_zero, or_true,
      Mk.atom.injEq, zero_ne_one, or_self, not_false_eq_true, Pi.one_apply, mul_one,
      Fin.reduceEq, add_zero, one_ne_zero, zero_add]
    rw [show ν .bot = 1 - (ν (.atom 0) + ν (.atom 1) + ν (.atom 2) + ν .top) by linarith]
    ring
  rw [← key]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    try first | exact absurd rfl hij | exact absurd rfl hil | exact absurd rfl hjl
  · rfl
  · exact sahiThree_swap_right ..
  · exact sahiThree_swap_left ..
  · exact (sahiThree_swap_right ..).trans (sahiThree_swap_left ..)
  · exact (sahiThree_swap_left ..).trans (sahiThree_swap_right ..)
  · exact (sahiThree_swap_left ..).trans
      ((sahiThree_swap_right ..).trans (sahiThree_swap_left ..))

/-- `(1 + o - m) H ≤ E₃(T₀, T₁, T₂)` for a law on `M₃` from independent bits, or a limit of such
laws. -/
theorem mul_H_le_sahiThree_avoid {ν : Mk 3 → ℝ}
    (hν : ν ∈ closure (finiteImageLaws (Mk 3))) :
    (1 + ν .bot - max (ν .bot) (ν .top)) * Mk.H ν ≤
      sahiThree ν ((avoid 0).indicator 1) ((avoid 1).indicator 1) ((avoid 2).indicator 1) := by
  rw [M3.closure_finiteImageLaws_three, Mk.regionI_three] at hν
  rw [sahiThree_avoid hν.1.2 (by decide) (by decide) (by decide), Mk.e_three_three]
  linarith [hν.2.2]

/-- `0 ≤ (1 + o - m) H` for a law on `M₃` from independent bits, or a limit of such laws. -/
theorem mul_H_nonneg {ν : Mk 3 → ℝ} (hν : ν ∈ closure (finiteImageLaws (Mk 3))) :
    0 ≤ (1 + ν .bot - max (ν .bot) (ν .top)) * Mk.H ν := by
  rw [M3.closure_finiteImageLaws_three, Mk.regionI_three] at hν
  have hle : ∀ v, ν v ≤ 1 := fun v => hν.1.2 ▸ single_le_sum (fun w _ => hν.1.1 w) (mem_univ v)
  exact mul_nonneg (by linarith [max_le (hle .bot) (hle .top), hν.1.1 .bot]) hν.2.1

/-- Three sets of colors: one contains another, or they are pairwise disjoint, or they are the
three sets with two colors. -/
private theorem three_color_sets : ∀ S₁ S₂ S₃ : Fin 3 → Bool,
    (S₁ ≤ S₂ ∨ S₂ ≤ S₁ ∨ S₁ ≤ S₃ ∨ S₃ ≤ S₁ ∨ S₂ ≤ S₃ ∨ S₃ ≤ S₂) ∨
    (∀ a, (S₁ a && S₂ a) = false ∧ (S₁ a && S₃ a) = false ∧ (S₂ a && S₃ a) = false) ∨
    ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      ∀ a, S₁ a = decide (a ≠ i) ∧ S₂ a = decide (a ≠ j) ∧ S₃ a = decide (a ≠ l) := by
  decide

/-- **Three colors**: under a law on `M₃` from independent bits, or a limit of such laws, Sahi's
inequality holds for every three up-sets of `M₃`. -/
theorem sahiThree_indicator_nonneg_of_mem_closure {ν : Mk 3 → ℝ}
    (hν : ν ∈ closure (finiteImageLaws (Mk 3))) {A B C : Set (Mk 3)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) (hC : IsUpperSet C) :
    0 ≤ sahiThree ν (A.indicator 1) (B.indicator 1) (C.indicator 1) := by
  classical
  have has := isAssociated_of_mem_closure hν
  obtain ⟨hν0, h1⟩ := closure_finiteImageLaws_subset_simplex hν
  -- one up-set contains another
  have hsub : ∀ {A B C : Set (Mk 3)}, IsUpperSet A → IsUpperSet B → IsUpperSet C →
      A ⊆ B → 0 ≤ sahiThree ν (A.indicator 1) (B.indicator 1) (C.indicator 1) :=
    fun hA hB hC h => sahiThree_indicator_nonneg_of_subset has hν0 h1 hA hB hC h
  by_cases h : A ⊆ B ∨ B ⊆ A ∨ A ⊆ C ∨ C ⊆ A ∨ B ⊆ C ∨ C ⊆ B
  · rcases h with h | h | h | h | h | h
    · exact hsub hA hB hC h
    · exact sahiThree_swap_left ν _ _ _ ▸ hsub hB hA hC h
    · exact sahiThree_swap_right ν _ _ _ ▸ hsub hA hC hB h
    · rw [sahiThree_swap_right, sahiThree_swap_left]
      exact hsub hC hA hB h
    · rw [sahiThree_swap_left, sahiThree_swap_right]
      exact hsub hB hC hA h
    · rw [sahiThree_swap_right, sahiThree_swap_left, sahiThree_swap_right]
      exact hsub hC hB hA h
  simp only [not_or] at h
  obtain ⟨hAB, hBA, hAC, hCA, hBC, hCB⟩ := h
  -- so none of them is empty or everything: each consists of the top and a set of colors
  have htop : ∀ {S T : Set (Mk 3)}, IsUpperSet S → ¬ S ⊆ T → .top ∈ S := fun hS h => by
    obtain ⟨x, hx, -⟩ := Set.not_subset.1 h
    exact hS (Or.inr (Or.inl rfl)) hx
  have hbot : ∀ {S T : Set (Mk 3)}, IsUpperSet T → ¬ S ⊆ T → .bot ∉ T := fun hT h hb =>
    h fun x _ => hT (Or.inl rfl) hb
  have hsets : ∀ {S T : Set (Mk 3)}, .bot ∉ S → .top ∈ T →
      ((fun a => decide (.atom a ∈ S)) ≤ fun a : Fin 3 => decide (.atom a ∈ T)) → S ⊆ T :=
    fun {S T} hS hT hle x hx => by
      cases x with
      | bot => exact absurd hx hS
      | top => exact hT
      | atom a => exact of_decide_eq_true (Bool.le_iff_imp.1 (hle a) (decide_eq_true hx))
  have tA := htop hA hAB
  have tB := htop hB hBA
  have tC := htop hC hCA
  have bA := hbot hA hBA
  have bB := hbot hB hAB
  have bC := hbot hC hAC
  rcases three_color_sets (fun a => decide (.atom a ∈ A)) (fun a => decide (.atom a ∈ B))
    (fun a => decide (.atom a ∈ C)) with h | h | ⟨i, j, l, hij, hil, hjl, h⟩
  · rcases h with h | h | h | h | h | h
    exacts [absurd (hsets bA tB h) hAB, absurd (hsets bB tA h) hBA, absurd (hsets bA tC h) hAC,
      absurd (hsets bC tA h) hCA, absurd (hsets bB tC h) hBC, absurd (hsets bC tB h) hCB]
  · -- any two of them have only the top in common
    simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not] at h
    have hi : ∀ {S T : Set (Mk 3)}, .bot ∉ S → .top ∈ S → .top ∈ T →
        (∀ a, .atom a ∈ S → .atom a ∉ T) → S ∩ T = {.top} := fun hS tS tT h => by
      ext x
      cases x with
      | bot => simp [hS]
      | top => simp [tS, tT]
      | atom a => simpa using h a
    refine sahiThree_indicator_nonneg_of_inter has hν0 h1 hA hB hC ?_
    rw [hi bA tA tB fun a => (h a).1, hi bA tA tC fun a => (h a).2.1,
      hi bB tB tC fun a => (h a).2.2, Set.inter_eq_left.2 (Set.singleton_subset_iff.2 tC),
      ← pow_three']
    exact pow_le_pow_of_le_one (mean_nonneg hν0 (Set.indicator_nonneg fun _ _ => zero_le_one))
      ((mean_mono hν0 (Set.indicator_le_self' fun _ _ => zero_le_one)).trans_eq (mean_one h1))
      (by norm_num)
  · -- the three up-sets with two colors
    have hi : ∀ {S : Set (Mk 3)} {i : Fin 3}, .bot ∉ S → .top ∈ S →
        (∀ a, decide (.atom a ∈ S) = decide (a ≠ i)) → S = avoid i := fun hS tS h => by
      ext x
      cases x with
      | bot => simp [hS, avoid]
      | top => simp [tS, avoid]
      | atom a => simpa [avoid] using decide_eq_decide.1 (h a)
    rw [hi bA tA fun a => (h a).1, hi bB tB fun a => (h a).2.1, hi bC tC fun a => (h a).2.2,
      sahiThree_avoid h1 hij hil hjl, ← sahiThree_avoid h1 (i := 0) (j := 1) (l := 2) (by decide)
        (by decide) (by decide)]
    exact (mul_H_nonneg hν).trans (mul_H_le_sahiThree_avoid hν)

/-- **If all three events occur often**: let `A₁, A₂, A₃` be increasing events of independent bits.
If it is at least as likely that all three occur as that at most one occurs, then Sahi's inequality
holds for them. -/
theorem sahiThree_indicator_nonneg_of_bernProb_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : IsBias p) {A₁ A₂ A₃ : Set (ι → Bool)} (h₁ : IsUpperSet A₁)
    (h₂ : IsUpperSet A₂) (h₃ : IsUpperSet A₃)
    (h : bernProb p (A₁ ∩ A₂ ∪ A₁ ∩ A₃ ∪ A₂ ∩ A₃)ᶜ ≤ bernProb p (A₁ ∩ A₂ ∩ A₃)) :
    0 ≤ sahiThree (bernWeight p) (A₁.indicator 1) (A₂.indicator 1) (A₃.indicator 1) :=
  sahiThree_indicator_nonneg_of_inter (isAssociated_bernWeight hp) (bernWeight_nonneg hp)
    (sum_bernWeight p) h₁ h₂ h₃ (M3.bernProb_inter_mul_le_sq hp h₁ h₂ h₃ h)

end PosetLaws.Sahi
