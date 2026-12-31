/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.Tests.Complete

/-!
# Placements with prescribed labels

Outline: `GUIDE.md` §10.14.

`exists_placement`: if the groups of labels follow one another, then there is a placement that
carries the witnesses of the phase test, the anchor `0, eᵢ, 2 eᵢ`, and a given reader.
-/

@[expose] public section

namespace Percolation.Lattice

variable {d : ℕ}

/-- A function on `ℕ` with prescribed values on the first `s` numbers and on the others. -/
private theorem exists_append {α : Type*} (s : ℕ) (f g : ℕ → α) :
    ∃ x : ℕ → α, (∀ v < s, x v = f v) ∧ ∀ v, x (s + v) = g v :=
  ⟨fun v => if v < s then f v else g (v - s), fun v hv => ite_eq_left hv, fun v => by simp⟩

/-- The labels of a clock as a list of sites. -/
private theorem exists_clockAt_of_eq (m : ℕ) (c : Clock d) : ∃ f : ℕ → Site d, ∀ (o : ℕ)
    (x : ℕ → Site d), (∀ v < (m + 1) ^ d + 2 * d, x (o + v) = f v) → ClockAt m o x c := by
  obtain ⟨f, hf₁, hf₂⟩ := exists_append ((m + 1) ^ d) (fun k => c.grid fun i => digit (m + 1) k i)
    fun v => if hv : v / 2 < d then c.sensor ⟨v / 2, hv⟩ ((-1) ^ (v % 2)) else 0
  refine ⟨f, fun o x hx => ⟨fun k hk => ?_, fun i s hs => ?_⟩⟩
  · rw [hx k (by omega), hf₁ k hk]
  · have hi := i.isLt
    have h₁ : (2 * (i : ℕ) + s) / 2 = i := by omega
    have h₂ : (2 * (i : ℕ) + s) % 2 = s := by omega
    rw [sensorLabel, hx _ (by omega), hf₂]
    simp only [h₁, h₂, hi, dite_true]

/-- **Placements with prescribed labels.** Let the groups of labels follow one another: the chain
from `0` on, the anchor from `oa` on, the two clocks, the grid, the probes and the unknowns. Then
some placement carries the witnesses of the phase test with the step length `h₀`, the anchor
`0, eᵢ, 2 eᵢ`, and the reader `a`. -/
theorem exists_placement {n : ℕ} (m l h₀ : ℕ) (i : Fin d) (a : Reader d (Fin n))
    {oa o₁ o₂ o o' o₃ : ℕ} (hoa : oa = phaseLength d + 3) (h₁ : o₁ = oa + 3)
    (h₂ : o₂ = o₁ + ((m + 1) ^ d + 2 * d)) (ho : o = o₂ + ((m + 1) ^ d + 2 * d))
    (ho' : o' = o + (l + 1) ^ d) (h₃ : o₃ = o' + 2 * d) :
    ∃ x : ℕ → Site d, ChainAt 0 h₀ i x ∧
      (x oa = 0 ∧ x (oa + 1) = step i ∧ x (oa + 2) = 2 • step i) ∧
        ReaderAt m l o₁ o₂ o o' o₃ x a := by
  obtain ⟨c₁, hc₁⟩ := exists_clockAt_of_eq m a.clock₁
  obtain ⟨c₂, hc₂⟩ := exists_clockAt_of_eq m a.clock₂
  obtain ⟨x₅, h₅, h₅'⟩ := exists_append (2 * d)
    (fun v => if hv : v / 2 < d then
      if v % 2 = 0 then a.probe ⟨v / 2, hv⟩ else a.probe' ⟨v / 2, hv⟩ else 0)
    fun v => if hv : v < n then a.var ⟨v, hv⟩ else 0
  obtain ⟨x₄, h₄, h₄'⟩ := exists_append ((l + 1) ^ d)
    (fun k => a.grid fun i => digit (l + 1) k i) x₅
  obtain ⟨x₃, h₃', h₃''⟩ := exists_append ((m + 1) ^ d + 2 * d) c₂ x₄
  obtain ⟨x₂, h₂', h₂''⟩ := exists_append ((m + 1) ^ d + 2 * d) c₁ x₃
  obtain ⟨x₁, h₁', h₁''⟩ := exists_append 3 (fun v => v • step i) x₂
  obtain ⟨x, hx, hx'⟩ := exists_append (phaseLength d + 3)
    (fun v => if v = 0 then 0 else if v = 1 then step i else ((v - 2) * h₀) • step i) x₁
  have e₁ : ∀ v, x (oa + v) = x₁ v := fun v => by rw [hoa, hx']
  have e₂ : ∀ v, x (o₁ + v) = x₂ v := fun v => by rw [h₁, Nat.add_assoc, e₁, h₁'']
  have e₃ : ∀ v, x (o₂ + v) = x₃ v := fun v => by rw [h₂, Nat.add_assoc, e₂, h₂'']
  have e₄ : ∀ v, x (o + v) = x₄ v := fun v => by rw [ho, Nat.add_assoc, e₃, h₃'']
  have e₅ : ∀ v, x (o' + v) = x₅ v := fun v => by rw [ho', Nat.add_assoc, e₄, h₄']
  refine ⟨x, ⟨?_, ?_, fun j hj => ?_⟩, ⟨?_, ?_, ?_⟩, hc₁ _ _ fun v hv => ?_,
    hc₂ _ _ fun v hv => ?_, fun k hk => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [hx 0 (by omega)]
    rfl
  · rw [hx _ (by omega)]
    rfl
  · rw [hx _ (by omega)]
    simp only [show ¬(0 + 2 + j = 0) by omega, show ¬(0 + 2 + j = 1) by omega, ite_false,
      show 0 + 2 + j - 2 = j by omega]
  · rw [← add_zero oa, e₁, h₁' 0 (by omega), zero_smul]
  · rw [e₁, h₁' 1 (by omega), one_smul]
  · rw [e₁, h₁' 2 (by omega)]
  · rw [e₂, h₂' v hv]
  · rw [e₃, h₃' v hv]
  · rw [e₄, h₄ k hk]
  · have hj := j.isLt
    have hq : 2 * (j : ℕ) / 2 = j := by omega
    have hr : 2 * (j : ℕ) % 2 = 0 := by omega
    rw [e₅, h₅ _ (by omega)]
    simp only [hq, hr, hj, dite_true, ite_true]
  · have hj := j.isLt
    have hq : (2 * (j : ℕ) + 1) / 2 = j := by omega
    have hr : (2 * (j : ℕ) + 1) % 2 = 1 := by omega
    rw [Nat.add_assoc, e₅, h₅ _ (by omega)]
    simp only [hq, hr, hj, dite_true, one_ne_zero, ite_false]
  · rw [h₃, Nat.add_assoc, e₅, h₅', dite_eq_left j.isLt]

end Percolation.Lattice
