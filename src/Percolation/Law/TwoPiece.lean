/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.TwoAnchor
public import Percolation.Law.JoinTrace
public import Mathlib.Tactic.LinearCombination

/-!
# Gluing two pieces at two terminals

The defect inequality becomes an equality for a pair of independent pieces. See `GUIDE.md` §1.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-- Separated-anchors case of `twoPiece_sup_rel`: when `¬σ 1 0` and `¬τ 1 0`. -/
private theorem twoPiece_sup_rel_of_sep {σ τ : Setoid (Fin 3)} (hnσ : ¬σ 1 0) (hnτ : ¬τ 1 0) :
    let J : Setoid (Fin 4) :=
      σ.map (![0, 1, 2] : Fin 3 → Fin 4) ⊔ τ.map (![0, 1, 3] : Fin 3 → Fin 4)
    (J 1 0 ↔ σ 1 0 ∨ τ 1 0) ∧
    (J 2 0 ↔ σ 2 0 ∨ (σ 2 1 ∧ τ 1 0)) ∧
    (J 2 1 ↔ σ 2 1 ∨ (σ 2 0 ∧ τ 1 0)) ∧
    (J 3 0 ↔ τ 2 0 ∨ (τ 2 1 ∧ σ 1 0)) ∧
    (J 3 1 ↔ τ 2 1 ∨ (τ 2 0 ∧ σ 1 0)) ∧
    (J 2 3 ↔ (σ 2 0 ∧ τ 2 0) ∨ (σ 2 1 ∧ τ 2 1) ∨
      (σ 2 0 ∧ τ 2 1 ∧ (σ 1 0 ∨ τ 1 0)) ∨ (σ 2 1 ∧ τ 2 0 ∧ (σ 1 0 ∨ τ 1 0))) := by
  classical
  intro J
  have hσ : ∀ a b : Fin 3, σ a b → J (![0, 1, 2] a) (![0, 1, 2] b) := fun a b h =>
    (le_sup_left : σ.map ![0, 1, 2] ≤ J) (Setoid.le_comap_map h)
  have hτ : ∀ a b : Fin 3, τ a b → J (![0, 1, 3] a) (![0, 1, 3] b) := fun a b h =>
    (le_sup_right : τ.map ![0, 1, 3] ≤ J) (Setoid.le_comap_map h)
  let g : Fin 4 → Fin 4 := fun x =>
    match x with
    | 0 => 0
    | 1 => 1
    | 2 => if σ 2 0 then 0 else if σ 2 1 then 1 else 2
    | 3 => if τ 2 0 then 0 else if τ 2 1 then 1 else 3
  have hσ_disj : ¬(σ 2 0 ∧ σ 2 1) := fun ⟨h1, h2⟩ => hnσ (σ.trans' (σ.symm' h2) h1)
  have hτ_disj : ¬(τ 2 0 ∧ τ 2 1) := fun ⟨h1, h2⟩ => hnτ (τ.trans' (τ.symm' h2) h1)
  have hle : J ≤ Setoid.ker g := sup_le
    (Setoid.gc_map_comap.l_le fun a b hab => by
      change g (![0, 1, 2] a) = g (![0, 1, 2] b)
      fin_cases a <;> fin_cases b <;>
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab ⊢
      · exact absurd (σ.symm' hab) hnσ
      · have h20 : σ 2 0 := σ.symm' hab; simp [g, h20]
      · exact absurd hab hnσ
      · have h21 : σ 2 1 := σ.symm' hab
        have h20 : ¬σ 2 0 := fun h => hσ_disj ⟨h, h21⟩
        simp [g, h20, h21]
      · have h20 : σ 2 0 := hab; simp [g, h20]
      · have h21 : σ 2 1 := hab
        have h20 : ¬σ 2 0 := fun h => hσ_disj ⟨h, h21⟩
        simp [g, h20, h21])
    (Setoid.gc_map_comap.l_le fun a b hab => by
      change g (![0, 1, 3] a) = g (![0, 1, 3] b)
      fin_cases a <;> fin_cases b <;>
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab ⊢
      · exact absurd (τ.symm' hab) hnτ
      · have h20 : τ 2 0 := τ.symm' hab; simp [g, h20]
      · exact absurd hab hnτ
      · have h21 : τ 2 1 := τ.symm' hab
        have h20 : ¬τ 2 0 := fun h => hτ_disj ⟨h, h21⟩
        simp [g, h20, h21]
      · have h20 : τ 2 0 := hab; simp [g, h20]
      · have h21 : τ 2 1 := hab
        have h20 : ¬τ 2 0 := fun h => hτ_disj ⟨h, h21⟩
        simp [g, h20, h21])
  have hge : Setoid.ker g ≤ J := fun x y hxy => by
    change g x = g y at hxy
    fin_cases x <;> fin_cases y
    · exact J.refl' 0
    · simp [g] at hxy
    · simp only [g] at hxy; split_ifs at hxy with h1 h2
      · exact J.symm' (hσ 2 0 h1)
      · exact absurd hxy (by decide)
      · exact absurd hxy (by decide)
    · simp only [g] at hxy; split_ifs at hxy with h1 h2
      · exact J.symm' (hτ 2 0 h1)
      · exact absurd hxy (by decide)
      · exact absurd hxy (by decide)
    · simp [g] at hxy
    · exact J.refl' 1
    · simp only [g] at hxy; split_ifs at hxy with h1 h2
      · exact absurd hxy (by decide)
      · exact J.symm' (hσ 2 1 h2)
      · exact absurd hxy (by decide)
    · simp only [g] at hxy; split_ifs at hxy with h1 h2
      · exact absurd hxy (by decide)
      · exact J.symm' (hτ 2 1 h2)
      · exact absurd hxy (by decide)
    · simp only [g] at hxy; split_ifs at hxy with h1 h2
      · exact hσ 2 0 h1
      · exact absurd hxy (by decide)
      · exact absurd hxy (by decide)
    · simp only [g] at hxy; split_ifs at hxy with h1 h2
      · exact absurd hxy (by decide)
      · exact hσ 2 1 h2
      · exact absurd hxy (by decide)
    · exact J.refl' 2
    · simp only [g] at hxy
      by_cases h20 : σ 2 0 <;> by_cases h21 : σ 2 1 <;>
        by_cases h30 : τ 2 0 <;> by_cases h31 : τ 2 1 <;>
        simp only [h20, h21, h30, h31, ↓reduceIte] at hxy
      all_goals first
        | exact J.trans' (hσ 2 0 h20) (J.symm' (hτ 2 0 h30))
        | exact J.trans' (hσ 2 1 h21) (J.symm' (hτ 2 1 h31))
        | exact absurd hxy (by decide)
    · simp only [g] at hxy; split_ifs at hxy with h1 h2
      · exact hτ 2 0 h1
      · exact absurd hxy (by decide)
      · exact absurd hxy (by decide)
    · simp only [g] at hxy; split_ifs at hxy with h1 h2
      · exact absurd hxy (by decide)
      · exact hτ 2 1 h2
      · exact absurd hxy (by decide)
    · simp only [g] at hxy
      by_cases h20 : σ 2 0 <;> by_cases h21 : σ 2 1 <;>
        by_cases h30 : τ 2 0 <;> by_cases h31 : τ 2 1 <;>
        simp only [h20, h21, h30, h31, ↓reduceIte] at hxy
      all_goals first
        | exact J.trans' (hτ 2 0 h30) (J.symm' (hσ 2 0 h20))
        | exact J.trans' (hτ 2 1 h31) (J.symm' (hσ 2 1 h21))
        | exact absurd hxy (by decide)
    · exact J.refl' 3
  have heq : J = Setoid.ker g := le_antisymm hle hge
  rw [heq]
  refine ⟨by simp [g, hnσ, hnτ], ?_, ?_, ?_, ?_, ?_⟩
  · change g 2 = 0 ↔ _; dsimp only [g]
    by_cases h20 : σ 2 0 <;> by_cases h21 : σ 2 1
    · exact absurd ⟨h20, h21⟩ hσ_disj
    · simp [h20, h21, hnτ]
    · simp [h20, h21, hnτ]
    · simp [h20, h21, hnτ]
  · change g 2 = 1 ↔ _; dsimp only [g]
    by_cases h20 : σ 2 0 <;> by_cases h21 : σ 2 1
    · exact absurd ⟨h20, h21⟩ hσ_disj
    · simp [h20, h21, hnτ]
    · simp [h20, h21, hnτ]
    · simp [h20, h21, hnτ]
  · change g 3 = 0 ↔ _; dsimp only [g]
    by_cases h30 : τ 2 0 <;> by_cases h31 : τ 2 1
    · exact absurd ⟨h30, h31⟩ hτ_disj
    · simp [h30, h31, hnσ]
    · simp [h30, h31, hnσ]
    · simp [h30, h31, hnσ]
  · change g 3 = 1 ↔ _; dsimp only [g]
    by_cases h30 : τ 2 0 <;> by_cases h31 : τ 2 1
    · exact absurd ⟨h30, h31⟩ hτ_disj
    · simp [h30, h31, hnσ]
    · simp [h30, h31, hnσ]
    · simp [h30, h31, hnσ]
  · change g 2 = g 3 ↔ _; dsimp only [g]; simp only [hnσ, hnτ, or_self, and_false, or_false]
    by_cases h20 : σ 2 0 <;> by_cases h21 : σ 2 1 <;>
      by_cases h30 : τ 2 0 <;> by_cases h31 : τ 2 1
    · exact absurd ⟨h20, h21⟩ hσ_disj
    · exact absurd ⟨h20, h21⟩ hσ_disj
    · exact absurd ⟨h20, h21⟩ hσ_disj
    · exact absurd ⟨h20, h21⟩ hσ_disj
    · exact absurd ⟨h30, h31⟩ hτ_disj
    · simp [h20, h21, h30, h31]
    · simp [h20, h21, h30, h31]
    · simp [h20, h21, h30, h31]
    · exact absurd ⟨h30, h31⟩ hτ_disj
    · simp [h20, h21, h30, h31]
    · simp [h20, h21, h30, h31]
    · simp [h20, h21, h30, h31]
    · exact absurd ⟨h30, h31⟩ hτ_disj
    · simp [h20, h21, h30, h31]
    · simp [h20, h21, h30, h31]
    · simp [h20, h21, h30, h31]

/-- Explicit relation characterization of `σ.map ![0, 1, 2] ⊔ τ.map ![0, 1, 3]` on `Fin 4`. -/
private theorem twoPiece_sup_rel (σ τ : Setoid (Fin 3)) :
    let J : Setoid (Fin 4) :=
      σ.map (![0, 1, 2] : Fin 3 → Fin 4) ⊔ τ.map (![0, 1, 3] : Fin 3 → Fin 4)
    (J 1 0 ↔ σ 1 0 ∨ τ 1 0) ∧
    (J 2 0 ↔ σ 2 0 ∨ (σ 2 1 ∧ τ 1 0)) ∧
    (J 2 1 ↔ σ 2 1 ∨ (σ 2 0 ∧ τ 1 0)) ∧
    (J 3 0 ↔ τ 2 0 ∨ (τ 2 1 ∧ σ 1 0)) ∧
    (J 3 1 ↔ τ 2 1 ∨ (τ 2 0 ∧ σ 1 0)) ∧
    (J 2 3 ↔ (σ 2 0 ∧ τ 2 0) ∨ (σ 2 1 ∧ τ 2 1) ∨
      (σ 2 0 ∧ τ 2 1 ∧ (σ 1 0 ∨ τ 1 0)) ∨ (σ 2 1 ∧ τ 2 0 ∧ (σ 1 0 ∨ τ 1 0))) := by
  classical
  intro J
  have hσ : ∀ a b : Fin 3, σ a b → J (![0, 1, 2] a) (![0, 1, 2] b) := fun a b h =>
    (le_sup_left : σ.map ![0, 1, 2] ≤ J) (Setoid.le_comap_map h)
  have hτ : ∀ a b : Fin 3, τ a b → J (![0, 1, 3] a) (![0, 1, 3] b) := fun a b h =>
    (le_sup_right : τ.map ![0, 1, 3] ≤ J) (Setoid.le_comap_map h)
  by_cases h01 : σ 1 0 ∨ τ 1 0
  · have hJ10 : J 1 0 := h01.elim (fun h => hσ 1 0 h) (fun h => hτ 1 0 h)
    let g : Fin 4 → Fin 3 := fun x =>
      match x with
      | 0 => 0
      | 1 => 0
      | 2 => if σ 2 0 ∨ σ 2 1 then 0 else 1
      | 3 => if τ 2 0 ∨ τ 2 1 then 0 else 2
    have hle : J ≤ Setoid.ker g := sup_le
      (Setoid.gc_map_comap.l_le fun a b hab => by
        change g (![0, 1, 2] a) = g (![0, 1, 2] b)
        fin_cases a <;> fin_cases b <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, g] at hab ⊢ <;>
          try rfl
        · have h20 : σ 2 0 := σ.symm' hab; simp [h20]
        · have h21 : σ 2 1 := σ.symm' hab; simp [h21]
        · have h20 : σ 2 0 := hab; simp [h20]
        · have h21 : σ 2 1 := hab; simp [h21])
      (Setoid.gc_map_comap.l_le fun a b hab => by
        change g (![0, 1, 3] a) = g (![0, 1, 3] b)
        fin_cases a <;> fin_cases b <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, g] at hab ⊢ <;>
          try rfl
        · have h20 : τ 2 0 := τ.symm' hab; simp [h20]
        · have h21 : τ 2 1 := τ.symm' hab; simp [h21]
        · have h20 : τ 2 0 := hab; simp [h20]
        · have h21 : τ 2 1 := hab; simp [h21])
    have hge : Setoid.ker g ≤ J := fun x y hxy => by
      change g x = g y at hxy
      fin_cases x <;> fin_cases y
      · exact J.refl' 0
      · exact J.symm' hJ10
      · simp only [g] at hxy
        split_ifs at hxy with h2
        · exact h2.elim (fun h => J.symm' (hσ 2 0 h))
            (fun h => J.trans' (J.symm' hJ10) (J.symm' (hσ 2 1 h)))
        · exact absurd hxy (by decide)
      · simp only [g] at hxy
        split_ifs at hxy with h3
        · exact h3.elim (fun h => J.symm' (hτ 2 0 h))
            (fun h => J.trans' (J.symm' hJ10) (J.symm' (hτ 2 1 h)))
        · exact absurd hxy (by decide)
      · exact hJ10
      · exact J.refl' 1
      · simp only [g] at hxy
        split_ifs at hxy with h2
        · exact h2.elim (fun h => J.trans' hJ10 (J.symm' (hσ 2 0 h))) (fun h => J.symm' (hσ 2 1 h))
        · exact absurd hxy (by decide)
      · simp only [g] at hxy
        split_ifs at hxy with h3
        · exact h3.elim (fun h => J.trans' hJ10 (J.symm' (hτ 2 0 h))) (fun h => J.symm' (hτ 2 1 h))
        · exact absurd hxy (by decide)
      · simp only [g] at hxy
        split_ifs at hxy with h2
        · exact h2.elim (fun h => hσ 2 0 h) (fun h => J.trans' (hσ 2 1 h) hJ10)
        · exact absurd hxy (by decide)
      · simp only [g] at hxy
        split_ifs at hxy with h2
        · exact h2.elim (fun h => J.trans' (hσ 2 0 h) (J.symm' hJ10)) (fun h => hσ 2 1 h)
        · exact absurd hxy (by decide)
      · exact J.refl' 2
      · simp only [g] at hxy
        split_ifs at hxy with h2 h3
        · have h20 : J 2 0 := h2.elim (fun h => hσ 2 0 h) (fun h => J.trans' (hσ 2 1 h) hJ10)
          have h30 : J 3 0 := h3.elim (fun h => hτ 2 0 h) (fun h => J.trans' (hτ 2 1 h) hJ10)
          exact J.trans' h20 (J.symm' h30)
        · exact absurd hxy (by decide)
        · exact absurd hxy (by decide)
        · exact absurd hxy (by decide)
      · simp only [g] at hxy
        split_ifs at hxy with h3
        · exact h3.elim (fun h => hτ 2 0 h) (fun h => J.trans' (hτ 2 1 h) hJ10)
        · exact absurd hxy (by decide)
      · simp only [g] at hxy
        split_ifs at hxy with h3
        · exact h3.elim (fun h => J.trans' (hτ 2 0 h) (J.symm' hJ10)) (fun h => hτ 2 1 h)
        · exact absurd hxy (by decide)
      · simp only [g] at hxy
        split_ifs at hxy with h3 h2
        · have h20 : J 2 0 := h2.elim (fun h => hσ 2 0 h) (fun h => J.trans' (hσ 2 1 h) hJ10)
          have h30 : J 3 0 := h3.elim (fun h => hτ 2 0 h) (fun h => J.trans' (hτ 2 1 h) hJ10)
          exact J.trans' h30 (J.symm' h20)
        · exact absurd hxy (by decide)
        · exact absurd hxy (by decide)
        · exact absurd hxy (by decide)
      · exact J.refl' 3
    have heq : J = Setoid.ker g := le_antisymm hle hge
    rw [heq]
    have h2 : (g 2 = 0) ↔ (σ 2 0 ∨ σ 2 1) := by
      dsimp only [g]; split_ifs with h <;> simp [h]
    have h3 : (g 3 = 0) ↔ (τ 2 0 ∨ τ 2 1) := by
      dsimp only [g]; split_ifs with h <;> simp [h]
    have h23 : (g 2 = g 3) ↔ (σ 2 0 ∨ σ 2 1) ∧ (τ 2 0 ∨ τ 2 1) := by
      by_cases ha : σ 2 0 ∨ σ 2 1 <;> by_cases hb : τ 2 0 ∨ τ 2 1 <;> simp [g, ha, hb]
    have hσ2 : σ 1 0 → (σ 2 0 ↔ σ 2 1) := fun h =>
      ⟨fun h' => σ.trans' h' (σ.symm' h), fun h' => σ.trans' h' h⟩
    have hτ2 : τ 1 0 → (τ 2 0 ↔ τ 2 1) := fun h =>
      ⟨fun h' => τ.trans' h' (τ.symm' h), fun h' => τ.trans' h' h⟩
    refine ⟨by simp [g, h01], ?_, ?_, ?_, ?_, ?_⟩
    · change g 2 = 0 ↔ _; rw [h2]; rcases h01 with h | h
      · exact ⟨fun h' => h'.elim Or.inl (fun h21 => Or.inl ((hσ2 h).2 h21)),
          fun h' => h'.elim Or.inl (fun ⟨h21, _⟩ => Or.inr h21)⟩
      · exact ⟨fun h' => h'.elim Or.inl (fun h21 => Or.inr ⟨h21, h⟩),
          fun h' => h'.elim Or.inl (fun ⟨h21, _⟩ => Or.inr h21)⟩
    · change g 2 = 0 ↔ _; rw [h2]; rcases h01 with h | h
      · exact ⟨fun h' => h'.elim (fun h20 => Or.inl ((hσ2 h).1 h20)) Or.inl,
          fun h' => h'.elim Or.inr (fun ⟨h20, _⟩ => Or.inl h20)⟩
      · exact ⟨fun h' => h'.elim (fun h20 => Or.inr ⟨h20, h⟩) Or.inl,
          fun h' => h'.elim Or.inr (fun ⟨h20, _⟩ => Or.inl h20)⟩
    · change g 3 = 0 ↔ _; rw [h3]; rcases h01 with h | h
      · exact ⟨fun h' => h'.elim Or.inl (fun h21 => Or.inr ⟨h21, h⟩),
          fun h' => h'.elim Or.inl (fun ⟨h21, _⟩ => Or.inr h21)⟩
      · exact ⟨fun h' => h'.elim Or.inl (fun h21 => Or.inl ((hτ2 h).2 h21)),
          fun h' => h'.elim Or.inl (fun ⟨h21, _⟩ => Or.inr h21)⟩
    · change g 3 = 0 ↔ _; rw [h3]; rcases h01 with h | h
      · exact ⟨fun h' => h'.elim (fun h20 => Or.inr ⟨h20, h⟩) Or.inl,
          fun h' => h'.elim Or.inr (fun ⟨h20, _⟩ => Or.inl h20)⟩
      · exact ⟨fun h' => h'.elim (fun h20 => Or.inl ((hτ2 h).1 h20)) Or.inl,
          fun h' => h'.elim Or.inr (fun ⟨h20, _⟩ => Or.inl h20)⟩
    · change g 2 = g 3 ↔ _; rw [h23]
      constructor
      · rintro ⟨ha | ha, hb | hb⟩
        · exact .inl ⟨ha, hb⟩
        · exact .inr (.inr (.inl ⟨ha, hb, h01⟩))
        · exact .inr (.inr (.inr ⟨ha, hb, h01⟩))
        · exact .inr (.inl ⟨ha, hb⟩)
      · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩)
        exacts [⟨.inl ha, .inl hb⟩, ⟨.inr ha, .inr hb⟩, ⟨.inl ha, .inr hb⟩, ⟨.inr ha, .inl hb⟩]
  · push Not at h01
    exact twoPiece_sup_rel_of_sep h01.1 h01.2

/-- Event equivalences for the join of two 3-terminal partitions meeting at `{0, 1}`. -/
private theorem twoPiece_sup_cases (σ τ : Setoid (Fin 3)) :
    let J := σ.map (![0, 1, 2] : Fin 3 → Fin 4) ⊔ τ.map (![0, 1, 3] : Fin 3 → Fin 4)
    (¬(J 2 3 ∧ ¬J 2 1 ∧ ¬J 2 0)) ∧
    ((J 1 0 ↔ σ 1 0 ∨ τ 1 0) ∧
     ((J 2 1 ∨ J 2 0) ↔ (σ 2 1 ∨ σ 2 0)) ∧
     ((J 3 1 ∨ J 3 0) ↔ (τ 2 1 ∨ τ 2 0)) ∧
     ((¬J 1 0 ∧ J 2 1) ↔ (¬σ 1 0 ∧ σ 2 1) ∧ ¬τ 1 0) ∧
     ((¬J 1 0 ∧ J 2 0) ↔ (¬σ 1 0 ∧ σ 2 0) ∧ ¬τ 1 0) ∧
     ((¬J 1 0 ∧ J 3 1) ↔ ¬σ 1 0 ∧ (¬τ 1 0 ∧ τ 2 1)) ∧
     ((¬J 1 0 ∧ J 3 0) ↔ ¬σ 1 0 ∧ (¬τ 1 0 ∧ τ 2 0)) ∧
     ((J 2 3) ↔ ((σ 2 1 ∨ σ 2 0) ∧ (τ 2 1 ∨ τ 2 0)) ∧
       ¬(¬J 1 0 ∧ J 2 1 ∧ J 3 0) ∧
       ¬(¬J 1 0 ∧ J 2 0 ∧ J 3 1))) := by
  intro J
  obtain ⟨h10, h20, h21, h30, h31, h23⟩ := twoPiece_sup_rel σ τ
  have hdisj2 : ¬σ 1 0 → ¬(σ 2 0 ∧ σ 2 1) := fun hn ⟨ha, hb⟩ => hn (σ.trans' (σ.symm' hb) ha)
  have hdisj3 : ¬τ 1 0 → ¬(τ 2 0 ∧ τ 2 1) := fun hn ⟨ha, hb⟩ => hn (τ.trans' (τ.symm' hb) ha)
  refine ⟨?_, h10, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h, hn21, hn20⟩
    rw [h23] at h; rw [h21] at hn21; rw [h20] at hn20
    rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _, _⟩ | ⟨ha, _, _⟩
    exacts [hn20 (.inl ha), hn21 (.inl ha), hn20 (.inl ha), hn21 (.inl ha)]
  · rw [h21, h20]; constructor
    · rintro ((h | ⟨h, _⟩) | (h | ⟨h, _⟩)) <;>
        [exact .inl h; exact .inr h; exact .inr h; exact .inl h]
    · rintro (h | h) <;> [exact .inl (.inl h); exact .inr (.inl h)]
  · rw [h31, h30]; constructor
    · rintro ((h | ⟨h, _⟩) | (h | ⟨h, _⟩)) <;>
        [exact .inl h; exact .inr h; exact .inr h; exact .inl h]
    · rintro (h | h) <;> [exact .inl (.inl h); exact .inr (.inl h)]
  · rw [h10, h21]; constructor
    · rintro ⟨hn, h | ⟨_, ht⟩⟩
      · exact ⟨⟨fun hs => hn (.inl hs), h⟩, fun ht => hn (.inr ht)⟩
      · exact absurd (.inr ht) hn
    · rintro ⟨⟨hns, h2⟩, hnt⟩; exact ⟨fun h => h.elim hns hnt, .inl h2⟩
  · rw [h10, h20]; constructor
    · rintro ⟨hn, h | ⟨_, ht⟩⟩
      · exact ⟨⟨fun hs => hn (.inl hs), h⟩, fun ht => hn (.inr ht)⟩
      · exact absurd (.inr ht) hn
    · rintro ⟨⟨hns, h2⟩, hnt⟩; exact ⟨fun h => h.elim hns hnt, .inl h2⟩
  · rw [h10, h31]; constructor
    · rintro ⟨hn, h | ⟨_, hs⟩⟩
      · exact ⟨fun hs => hn (.inl hs), ⟨fun ht => hn (.inr ht), h⟩⟩
      · exact absurd (.inl hs) hn
    · rintro ⟨hns, ⟨hnt, h3⟩⟩; exact ⟨fun h => h.elim hns hnt, .inl h3⟩
  · rw [h10, h30]; constructor
    · rintro ⟨hn, h | ⟨_, hs⟩⟩
      · exact ⟨fun hs => hn (.inl hs), ⟨fun ht => hn (.inr ht), h⟩⟩
      · exact absurd (.inl hs) hn
    · rintro ⟨hns, ⟨hnt, h3⟩⟩; exact ⟨fun h => h.elim hns hnt, .inl h3⟩
  · rw [h23, h10, h21, h20, h31, h30]
    constructor
    · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3, h01⟩ | ⟨h2, h3, h01⟩)
      · refine ⟨⟨.inr h2, .inr h3⟩, ?_, ?_⟩
        · rintro ⟨hn, h2' | ⟨_, ht⟩, _⟩
          · exact hdisj2 (fun hs => hn (.inl hs)) ⟨h2, h2'⟩
          · exact hn (.inr ht)
        · rintro ⟨hn, _, h3' | ⟨_, hs⟩⟩
          · exact hdisj3 (fun ht => hn (.inr ht)) ⟨h3, h3'⟩
          · exact hn (.inl hs)
      · refine ⟨⟨.inl h2, .inl h3⟩, ?_, ?_⟩
        · rintro ⟨hn, _, h3' | ⟨_, hs⟩⟩
          · exact hdisj3 (fun ht => hn (.inr ht)) ⟨h3', h3⟩
          · exact hn (.inl hs)
        · rintro ⟨hn, h2' | ⟨_, ht⟩, _⟩
          · exact hdisj2 (fun hs => hn (.inl hs)) ⟨h2', h2⟩
          · exact hn (.inr ht)
      · exact ⟨⟨.inr h2, .inl h3⟩, fun ⟨hn, _, _⟩ => hn h01, fun ⟨hn, _, _⟩ => hn h01⟩
      · exact ⟨⟨.inl h2, .inr h3⟩, fun ⟨hn, _, _⟩ => hn h01, fun ⟨hn, _, _⟩ => hn h01⟩
    · rintro ⟨⟨h2 | h2, h3 | h3⟩, hn1, hn2⟩
      · exact .inr (.inl ⟨h2, h3⟩)
      · by_cases h01 : σ 1 0 ∨ τ 1 0
        · exact .inr (.inr (.inr ⟨h2, h3, h01⟩))
        · exact absurd ⟨h01, .inl h2, .inl h3⟩ hn1
      · by_cases h01 : σ 1 0 ∨ τ 1 0
        · exact .inr (.inr (.inl ⟨h2, h3, h01⟩))
        · exact absurd ⟨h01, .inl h2, .inl h3⟩ hn2
      · exact .inl ⟨h2, h3⟩

/-- Event factorization on a two-piece law `μ₁ ⊔ μ₂` sharing `{0, 1}`. -/
private theorem twoPiece_factor {μ₁ μ₂ : Setoid (Fin 3) → ℝ}
    (P₁ P₂ : Set (Setoid (Fin 3))) (A : Set (Setoid (Fin 4)))
    (hA : ∀ σ τ : Setoid (Fin 3),
      (σ.map (![0, 1, 2] : Fin 3 → Fin 4) ⊔ τ.map (![0, 1, 3] : Fin 3 → Fin 4)) ∈ A ↔
        σ ∈ P₁ ∧ τ ∈ P₂) :
    lawProb (lawJoin (lawMap (![0, 1, 2] : Fin 3 → Fin 4) μ₁)
      (lawMap (![0, 1, 3] : Fin 3 → Fin 4) μ₂)) A = lawProb μ₁ P₁ * lawProb μ₂ P₂ := by
  rw [lawProb_eq_sum_mul, sum_lawJoin_mul]
  simp only [← Finset.mul_sum, mul_assoc, sum_lawMap_mul]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [lawProb_eq_sum_mul, lawProb_eq_sum_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have hA' := hA σ τ
  by_cases h1' : σ ∈ P₁ <;> by_cases h2' : τ ∈ P₂
  · simp only [Set.indicator_of_mem h1', Set.indicator_of_mem h2',
      Set.indicator_of_mem (hA'.2 ⟨h1', h2'⟩), Pi.one_apply]; ring
  · have hnot : σ.map (![0, 1, 2] : Fin 3 → Fin 4) ⊔ τ.map (![0, 1, 3] : Fin 3 → Fin 4) ∉ A :=
      fun h => h2' (hA'.1 h).2
    simp only [Set.indicator_of_notMem h2', Set.indicator_of_notMem hnot]; ring
  · have hnot : σ.map (![0, 1, 2] : Fin 3 → Fin 4) ⊔ τ.map (![0, 1, 3] : Fin 3 → Fin 4) ∉ A :=
      fun h => h1' (hA'.1 h).1
    simp only [Set.indicator_of_notMem h1', Set.indicator_of_notMem hnot]; ring
  · have hnot : σ.map (![0, 1, 2] : Fin 3 → Fin 4) ⊔ τ.map (![0, 1, 3] : Fin 3 → Fin 4) ∉ A :=
      fun h => h1' (hA'.1 h).1
    simp only [Set.indicator_of_notMem h1', Set.indicator_of_notMem h2',
      Set.indicator_of_notMem hnot]; ring

private theorem twoPiece_event_split (μ : Setoid (Fin 4) → ℝ) :
    lawProb μ ({π | π 2 1 ∨ π 2 0} ∩ {π | π 3 1 ∨ π 3 0}) =
      lawProb μ {π | (π 2 1 ∨ π 2 0) ∧ (π 3 1 ∨ π 3 0) ∧ π 2 3} +
        lawProb μ {π | ¬π 1 0 ∧ π 2 1 ∧ π 3 0} + lawProb μ {π | ¬π 1 0 ∧ π 2 0 ∧ π 3 1} := by
  have hsplit : {π : Setoid (Fin 4) | (π 2 1 ∨ π 2 0) ∧ (π 3 1 ∨ π 3 0)} =
      (({π | (π 2 1 ∨ π 2 0) ∧ (π 3 1 ∨ π 3 0) ∧ π 2 3} ∪
        {π | ¬π 1 0 ∧ π 2 1 ∧ π 3 0}) ∪ {π | ¬π 1 0 ∧ π 2 0 ∧ π 3 1}) := by
    ext π; simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨hi, hj⟩
      by_cases h23 : π 2 3
      · exact .inl (.inl ⟨hi, hj, h23⟩)
      · rcases hi with h21 | h20 <;> rcases hj with h31 | h30
        · exact absurd (π.trans' h21 (π.symm' h31)) h23
        · exact .inl (.inr ⟨fun h10 => h23 (π.trans' (π.trans' h21 h10) (π.symm' h30)), h21, h30⟩)
        · exact .inr
            ⟨fun h10 => h23 (π.trans' h20 (π.trans' (π.symm' h10) (π.symm' h31))), h20, h31⟩
        · exact absurd (π.trans' h20 (π.symm' h30)) h23
    · rintro ((⟨hi, hj, _⟩ | ⟨_, h21, h30⟩) | ⟨_, h20, h31⟩)
      · exact ⟨hi, hj⟩
      · exact ⟨.inl h21, .inr h30⟩
      · exact ⟨.inr h20, .inl h31⟩
  have hdA : Disjoint ({π : Setoid (Fin 4) | (π 2 1 ∨ π 2 0) ∧ (π 3 1 ∨ π 3 0) ∧ π 2 3})
      {π | ¬π 1 0 ∧ π 2 1 ∧ π 3 0} :=
    Set.disjoint_left.2 fun π ⟨_, _, h23⟩ ⟨h10, h21, h30⟩ =>
      h10 (π.trans' (π.symm' h21) (π.trans' h23 h30))
  have hdB : Disjoint ({π : Setoid (Fin 4) | (π 2 1 ∨ π 2 0) ∧ (π 3 1 ∨ π 3 0) ∧ π 2 3} ∪
      {π | ¬π 1 0 ∧ π 2 1 ∧ π 3 0}) {π | ¬π 1 0 ∧ π 2 0 ∧ π 3 1} :=
    Set.disjoint_left.2 fun π h ⟨h10, h20, h31⟩ => by
      rcases h with ⟨_, _, h23⟩ | ⟨_, h21, _⟩
      · exact h10 (π.trans' (π.symm' h31) (π.trans' (π.symm' h23) h20))
      · exact h10 (π.trans' (π.symm' h21) h20)
  change lawProb μ {π | (π 2 1 ∨ π 2 0) ∧ (π 3 1 ∨ π 3 0)} = _
  rw [hsplit, lawProb_union μ hdB, lawProb_union μ hdA]

/-- Algebraic decomposition of `P_{23}` on a two-piece law `μ₁ ⊔ μ₂` sharing `{0, 1}`. -/
private theorem twoPiece_connProb_23 {μ₁ μ₂ : Setoid (Fin 3) → ℝ} :
    let μ := lawJoin (lawMap (![0, 1, 2] : Fin 3 → Fin 4) μ₁)
      (lawMap (![0, 1, 3] : Fin 3 → Fin 4) μ₂)
    let H1 := lawProb μ₁ {σ | σ 2 1 ∨ σ 2 0}
    let H2 := lawProb μ₂ {τ | τ 2 1 ∨ τ 2 0}
    let a1 := lawProb μ₁ {σ | ¬σ 1 0 ∧ σ 2 1}
    let b1 := lawProb μ₁ {σ | ¬σ 1 0 ∧ σ 2 0}
    let a2 := lawProb μ₂ {τ | ¬τ 1 0 ∧ τ 2 1}
    let b2 := lawProb μ₂ {τ | ¬τ 1 0 ∧ τ 2 0}
    connProb μ 2 3 = H1 * H2 - a1 * b2 - b1 * a2 := by
  intro μ H1 H2 a1 b1 a2 b2
  have hμ_prob (A : Set (Setoid (Fin 4))) :
      lawProb μ A = ∑ σ : Setoid (Fin 3), ∑ τ : Setoid (Fin 3),
        μ₁ σ * μ₂ τ * A.indicator 1 (σ.map (![0, 1, 2] : Fin 3 → Fin 4) ⊔
          τ.map (![0, 1, 3] : Fin 3 → Fin 4)) := by
    rw [lawProb_eq_sum_mul]
    simp only [μ, sum_lawJoin_mul]
    simp only [← Finset.mul_sum, mul_assoc, sum_lawMap_mul]
  let J : Setoid (Fin 3) → Setoid (Fin 3) → Setoid (Fin 4) := fun σ τ =>
    σ.map (![0, 1, 2] : Fin 3 → Fin 4) ⊔ τ.map (![0, 1, 3] : Fin 3 → Fin 4)
  have hJ_cases := twoPiece_sup_cases
  have hH_both : lawProb μ ({π | π 2 1 ∨ π 2 0} ∩ {π | π 3 1 ∨ π 3 0}) = H1 * H2 :=
    twoPiece_factor _ _ _ fun σ τ => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨ha, hb⟩ => ⟨(hJ_cases σ τ).2.2.1.1 ha, (hJ_cases σ τ).2.2.2.1.1 hb⟩,
        fun ⟨ha, hb⟩ => ⟨(hJ_cases σ τ).2.2.1.2 ha, (hJ_cases σ τ).2.2.2.1.2 hb⟩⟩
  have hO1 : lawProb μ {π | ¬π 1 0 ∧ π 2 1 ∧ π 3 0} = a1 * b2 :=
    twoPiece_factor _ _ _ fun σ τ => by
      have ha := (hJ_cases σ τ).2.2.2.2.1
      have hb := (hJ_cases σ τ).2.2.2.2.2.2.2.1
      exact ⟨fun ⟨h, x, y⟩ => ⟨(ha.mp ⟨h, x⟩).1, (hb.mp ⟨h, y⟩).2⟩,
        fun ⟨x, y⟩ => ⟨(ha.mpr ⟨x, y.1⟩).1, (ha.mpr ⟨x, y.1⟩).2, (hb.mpr ⟨x.1, y⟩).2⟩⟩
  have hO2 : lawProb μ {π | ¬π 1 0 ∧ π 2 0 ∧ π 3 1} = b1 * a2 :=
    twoPiece_factor _ _ _ fun σ τ => by
      have ha := (hJ_cases σ τ).2.2.2.2.2.1
      have hb := (hJ_cases σ τ).2.2.2.2.2.2.1
      exact ⟨fun ⟨h, x, y⟩ => ⟨(ha.mp ⟨h, x⟩).1, (hb.mp ⟨h, y⟩).2⟩,
        fun ⟨x, y⟩ => ⟨(ha.mpr ⟨x, y.1⟩).1, (ha.mpr ⟨x, y.1⟩).2, (hb.mpr ⟨x.1, y⟩).2⟩⟩
  have hP23_eq : lawProb μ {π | (π 2 1 ∨ π 2 0) ∧ (π 3 1 ∨ π 3 0) ∧ π 2 3} = connProb μ 2 3 := by
    rw [connProb_def, hμ_prob, hμ_prob]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    have h := (hJ_cases σ τ).2.2.2.2.2.2.2.2
    have h' : (J σ τ 2 1 ∨ J σ τ 2 0) ∧ (J σ τ 3 1 ∨ J σ τ 3 0) ∧ J σ τ 2 3 ↔ J σ τ 2 3 :=
      ⟨fun x => x.2.2, fun h23 =>
        ⟨(hJ_cases σ τ).2.2.1.2 (h.1 h23).1.1,
         (hJ_cases σ τ).2.2.2.1.2 (h.1 h23).1.2, h23⟩⟩
    by_cases hc : (σ.map (![0, 1, 2] : Fin 3 → Fin 4) ⊔ τ.map (![0, 1, 3] : Fin 3 → Fin 4)) 2 3
    · rw [Set.indicator_of_mem (h'.2 hc), Set.indicator_of_mem hc]
    · rw [Set.indicator_of_notMem (mt h'.1 hc), Set.indicator_of_notMem hc]
  have htot := twoPiece_event_split μ
  rw [hP23_eq, hO1, hO2] at htot
  linarith only [hH_both, htot]

/-- **Two-piece equality**: on `Fin 4` with anchors `c = 0, b = 1` and exterior labels `i = 2,
j = 3`, joining two independent three-terminal laws meeting only at `{0, 1}` gives `F_{23} = 0`
and equality in both `twoAnchor_defect_ineq` and `twoAnchor_exactBlock_ineq`. -/
theorem twoAnchor_twoPiece_eq {μ₁ μ₂ : Setoid (Fin 3) → ℝ}
    (h1 : ∑ π, μ₁ π = 1) (h2 : ∑ π, μ₂ π = 1) :
    let μ := lawJoin (lawMap (![0, 1, 2] : Fin 3 → Fin 4) μ₁)
      (lawMap (![0, 1, 3] : Fin 3 → Fin 4) μ₂)
    twoAnchorDiagBlock μ 1 0 2 3 = 0 ∧
    (1 - connProb μ 1 0) * twoAnchorY μ 0 2 3 =
      twoAnchorDelta μ 1 0 2 * twoAnchorX μ 1 0 3 +
      twoAnchorDelta μ 1 0 3 * twoAnchorX μ 1 0 2 -
      (1 + connProb μ 1 0) * twoAnchorDelta μ 1 0 2 * twoAnchorDelta μ 1 0 3 ∧
    (1 - connProb μ 1 0 ^ 2) * twoAnchorY μ 0 2 3 -
      twoAnchorX μ 1 0 2 * twoAnchorX μ 1 0 3 +
      twoAnchorU μ 1 0 2 * twoAnchorU μ 1 0 3 = 0 := by
  intro μ
  have hJ_cases := twoPiece_sup_cases
  have hF0 : twoAnchorDiagBlock μ 1 0 2 3 = 0 := by
    rw [twoAnchorDiagBlock_def,
      twoPiece_factor (μ₁ := μ₁) (μ₂ := μ₂) ∅ ∅ _ fun σ τ => by simp [(hJ_cases σ τ).1]]
    simp [lawProb_def]
  set d1 := lawProb μ₁ {σ | ¬σ 1 0}
  set d2 := lawProb μ₂ {τ | ¬τ 1 0}
  set H1 := lawProb μ₁ {σ | σ 2 1 ∨ σ 2 0}
  set H2 := lawProb μ₂ {τ | τ 2 1 ∨ τ 2 0}
  set a1 := lawProb μ₁ {σ | ¬σ 1 0 ∧ σ 2 1}
  set b1 := lawProb μ₁ {σ | ¬σ 1 0 ∧ σ 2 0}
  set a2 := lawProb μ₂ {τ | ¬τ 1 0 ∧ τ 2 1}
  set b2 := lawProb μ₂ {τ | ¬τ 1 0 ∧ τ 2 0}
  have hd_eq : lawProb μ {π | ¬π 1 0} = d1 * d2 :=
    twoPiece_factor _ _ _ fun σ τ => by simp [(hJ_cases σ τ).2.1]
  have hd_one : 1 - connProb μ 1 0 = d1 * d2 := by
    have hsumμ : ∑ π, μ π = 1 := by rw [sum_lawJoin, sum_lawMap, sum_lawMap, h1, h2, mul_one]
    have hu := lawProb_union μ (A := {π : Setoid (Fin 4) | π 1 0}) (B := {π | ¬π 1 0})
      (Set.disjoint_left.2 fun _ ha hb => hb ha)
    have huniv : ({π : Setoid (Fin 4) | π 1 0} ∪ {π | ¬π 1 0}) = Set.univ := by ext π; simp [em]
    rw [huniv, lawProb_univ, hsumμ, ← connProb_def, hd_eq] at hu
    linarith only [hu]
  have hH_2 : lawProb μ {π | π 2 1 ∨ π 2 0} = H1 := by
    have := twoPiece_factor (μ₁ := μ₁) (μ₂ := μ₂) {σ | σ 2 1 ∨ σ 2 0} Set.univ
      {π | π 2 1 ∨ π 2 0} fun σ τ => by simp [(hJ_cases σ τ).2.2.1]
    rw [lawProb_univ, h2, mul_one] at this; exact this
  have hH_3 : lawProb μ {π | π 3 1 ∨ π 3 0} = H2 := by
    have := twoPiece_factor (μ₁ := μ₁) (μ₂ := μ₂) Set.univ {τ | τ 2 1 ∨ τ 2 0}
      {π | π 3 1 ∨ π 3 0} fun σ τ => by simp [(hJ_cases σ τ).2.2.2.1]
    rw [lawProb_univ, h1, one_mul] at this; exact this
  have hA2 : twoAnchorDelta μ 1 0 2 = a1 * d2 := by
    rw [twoAnchorDelta_def]
    exact twoPiece_factor _ _ _ fun σ τ => by
      have h := (hJ_cases σ τ).2.2.2.2.1
      simp only [Set.mem_ofPred_eq] at h ⊢; tauto
  have hB2 : lawProb μ {π | ¬π 1 0 ∧ π 2 0} = b1 * d2 :=
    twoPiece_factor _ _ _ fun σ τ => (hJ_cases σ τ).2.2.2.2.2.1
  have hA3 : twoAnchorDelta μ 1 0 3 = d1 * a2 := by
    rw [twoAnchorDelta_def]
    exact twoPiece_factor _ _ _ fun σ τ => by
      have h := (hJ_cases σ τ).2.2.2.2.2.2.1
      simp only [Set.mem_ofPred_eq] at h ⊢; tauto
  have hB3 : lawProb μ {π | ¬π 1 0 ∧ π 3 0} = d1 * b2 :=
    twoPiece_factor _ _ _ fun σ τ => (hJ_cases σ τ).2.2.2.2.2.2.2.1
  have hP23 : connProb μ 2 3 = H1 * H2 - a1 * b2 - b1 * a2 := twoPiece_connProb_23
  obtain ⟨hi1, -, hi2⟩ := lawProb_hitAnchor_identities μ 1 0 2
  obtain ⟨hj1, -, hj2⟩ := lawProb_hitAnchor_identities μ 1 0 3
  change lawProb μ {π | π 2 1 ∨ π 2 0} = connProb μ 2 0 + twoAnchorDelta μ 1 0 2 at hi1
  change lawProb μ {π | π 3 1 ∨ π 3 0} = connProb μ 3 0 + twoAnchorDelta μ 1 0 3 at hj1
  change lawProb μ _ = connProb μ 2 0 - connProb μ 2 1 + twoAnchorDelta μ 1 0 2 at hi2
  change lawProb μ _ = connProb μ 3 0 - connProb μ 3 1 + twoAnchorDelta μ 1 0 3 at hj2
  rw [hH_2, hA2] at hi1; rw [hB2, hA2] at hi2
  rw [hH_3, hA3] at hj1; rw [hB3, hA3] at hj2
  have ht : connProb μ 1 0 = 1 - d1 * d2 := by linarith only [hd_one]
  have hmain : (1 - connProb μ 1 0) * twoAnchorY μ 0 2 3 =
      twoAnchorDelta μ 1 0 2 * twoAnchorX μ 1 0 3 +
      twoAnchorDelta μ 1 0 3 * twoAnchorX μ 1 0 2 -
      (1 + connProb μ 1 0) * twoAnchorDelta μ 1 0 2 * twoAnchorDelta μ 1 0 3 := by
    rw [twoAnchorY_def, twoAnchorX_def, twoAnchorX_def, hP23, hA2, hA3, ht]
    linear_combination (d1 * d2 * (connProb μ 3 0 + d1 * a2)) * hi1
      + (d1 * d2 * H1) * hj1 - (d1 * a2) * hi2 - (a1 * d2) * hj2
  refine ⟨hF0, hmain, ?_⟩
  rw [twoAnchorU_def, twoAnchorU_def]
  linear_combination (1 + connProb μ 1 0) * hmain

end Percolation
