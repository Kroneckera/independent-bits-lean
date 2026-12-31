/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.BitCount
public import PosetLaws.Undecidability.CombLaw.Defs

/-!
# The experiment with names

There are three types `0, 1, 2` and `n` names `0, …, n - 1`. For every type `i` and every name `a`
there is a bit `x (i, a)`; if it is `1`, the name `a` of type `i` is present. The report
(`nameReport`) consists of twelve bits: for every type, whether some name of this type is present,
and for any two types `i < j` and every sign `<, =, >`, whether the sign occurs between a present
name of type `i` and a present name of type `j`. The report is an increasing function of the bits
(`monotone_nameReport`). Its law for independent bits with the same bias `p` is `nameLaw n p`. It is
the law of an increasing map of `3 n` independent bits (`nameLaw_mem_finiteImageLawsDim`).

A word `y` of twelve bits is read by `Present y i` (the bit of type `i`) and `Shows y i j σ` (the
bit of the sign `σ` between the types `i` and `j`, in any order; between a type and itself there is
only the sign `=`).

Source: *Monotone Functions of Independent Bits*, the chapter on the number of bits.
-/

@[expose] public section

namespace PosetLaws.ManyBits

open Finset BernoulliCube PosetLaws.Undecidability PosetLaws.Laws

/-! ### Reading twelve bits -/

/-- The position of a sign among `<, =, >`. -/
def signIndex : Ordering → Fin 3
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- The bit of type `i` is on. -/
def Present (y : Cube 12) (i : Fin 3) : Prop := y (presBit i) = true

/-- The bit of the sign `σ` between the types `i` and `j` is on. Between `j` and `i` the sign is
turned around, and between a type and itself only the sign `=` can occur. -/
def Shows (y : Cube 12) (i j : Fin 3) (σ : Ordering) : Prop :=
  if i < j then y (signBit (i + j - 1) (signIndex σ)) = true
  else if j < i then y (signBit (j + i - 1) (signIndex σ.swap)) = true
  else σ = .eq ∧ Present y i

/-- A larger word has more types that are present. -/
theorem Present.mono {y y' : Cube 12} (h : y ≤ y') {i : Fin 3} (hy : Present y i) :
    Present y' i :=
  Bool.eq_true_of_true_le (hy ▸ h (presBit i))

/-- A larger word shows more signs. -/
theorem Shows.mono {y y' : Cube 12} (h : y ≤ y') {i j : Fin 3} {σ : Ordering}
    (hy : Shows y i j σ) : Shows y' i j σ := by
  have hb {m : Fin 12} (hm : y m = true) : y' m = true := Bool.eq_true_of_true_le (hm ▸ h m)
  unfold Shows at *
  split_ifs at * with h₁ h₂
  exacts [hb hy, hb hy, ⟨hy.1, hy.2.mono h⟩]

/-! ### The report -/

variable {n : ℕ}

/-- **The report of the experiment with names**: the positions `0, 1, 2` say whether some name of
the type is present, and the position `3 + 3 π + a` says whether the sign with the number `a` occurs
between the present names of the two types of the pair `π`. -/
def nameReport (x : Fin 3 × Fin n → Bool) : Cube 12 := fun m =>
  if h : (m : ℕ) < 3 then decide (∃ a, x (⟨m, h⟩, a) = true)
  else decide (∃ a b, x ((typePair ⟨((m : ℕ) - 3) / 3, by omega⟩).1, a) = true ∧
    x ((typePair ⟨((m : ℕ) - 3) / 3, by omega⟩).2, b) = true ∧
      signIndex (cmp a b) = ⟨((m : ℕ) - 3) % 3, by omega⟩)

/-- The type `i` is reported as present if some name of type `i` is present. -/
theorem present_nameReport {x : Fin 3 × Fin n → Bool} {i : Fin 3} :
    Present (nameReport x) i ↔ ∃ a, x (i, a) = true := by
  unfold Present nameReport
  rw [dite_eq_left (show (presBit i : ℕ) < 3 from i.is_lt)]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- The report shows the sign `σ` between the types `i` and `j` if it occurs between two present
names of these types. -/
theorem shows_nameReport {x : Fin 3 × Fin n → Bool} {i j : Fin 3} {σ : Ordering} :
    Shows (nameReport x) i j σ ↔
      ∃ a b, x (i, a) = true ∧ x (j, b) = true ∧ cmp a b = σ ∧ (i = j → a = b) := by
  have hinj : Function.Injective signIndex := by decide
  have hlt {i j : Fin 3} (hij : i < j) (σ : Ordering) :
      nameReport x (signBit (i + j - 1) (signIndex σ)) = true ↔
        ∃ a b, x (i, a) = true ∧ x (j, b) = true ∧ cmp a b = σ := by
    have hπ : typePair (i + j - 1) = (i, j) := by decide +revert
    have h₁ : ((3 + 3 * ((i + j - 1 : Fin 3) : ℕ) + (signIndex σ : ℕ) - 3) / 3) =
      ((i + j - 1 : Fin 3) : ℕ) := by omega
    have h₂ : ((3 + 3 * ((i + j - 1 : Fin 3) : ℕ) + (signIndex σ : ℕ) - 3) % 3) =
      (signIndex σ : ℕ) := by omega
    simp only [nameReport, signBit, h₁, h₂, Fin.eta, hπ, hinj.eq_iff]
    rw [dite_eq_right (by omega), decide_eq_true_iff]
  unfold Shows
  split_ifs with h₁ h₂
  · simp only [hlt h₁, h₁.ne, false_imp_iff, and_true]
  · rw [hlt h₂, exists_comm]
    simp only [h₂.ne', false_imp_iff, and_true]
    refine exists_congr fun a => exists_congr fun b => ?_
    rw [← cmp_swap a b, Ordering.swap_inj]
    tauto
  · obtain rfl : i = j := le_antisymm (not_lt.1 h₂) (not_lt.1 h₁)
    rw [present_nameReport]
    constructor
    · rintro ⟨rfl, a, ha⟩
      exact ⟨a, a, ha, ha, cmp_self_eq_eq a, fun _ => rfl⟩
    · rintro ⟨a, b, ha, -, rfl, hab⟩
      rw [hab rfl, cmp_self_eq_eq]
      exact ⟨rfl, _, hab rfl ▸ ha⟩

/-- If one more name becomes present, no type and no sign disappears from the report. -/
theorem monotone_nameReport : Monotone (nameReport (n := n)) := fun x x' h m => by
  have hx {e : Fin 3 × Fin n} (he : x e = true) : x' e = true :=
    Bool.eq_true_of_true_le (he ▸ h e)
  unfold nameReport
  split_ifs
  · refine Bool.le_iff_imp.2 fun h => decide_eq_true ?_
    obtain ⟨a, ha⟩ := of_decide_eq_true h
    exact ⟨a, hx ha⟩
  · refine Bool.le_iff_imp.2 fun h => decide_eq_true ?_
    obtain ⟨a, b, ha, hb, h⟩ := of_decide_eq_true h
    exact ⟨a, b, hx ha, hx hb, h⟩

/-- **The law of the names**: the law of the report of the experiment with `n` names, when all bits
are independent with the bias `p`. -/
noncomputable def nameLaw (n : ℕ) (p : ℝ) : Cube 12 → ℝ :=
  readingLaw (fun _ : Fin 3 × Fin n => p) nameReport

/-- The law of the names is the law of an increasing map of `3 n` independent bits. -/
theorem nameLaw_mem_finiteImageLawsDim (n : ℕ) {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    nameLaw n p ∈ finiteImageLawsDim (Cube 12) (3 * n) :=
  readingLaw_mem_finiteImageLawsDim (fun _ => hp) monotone_nameReport (by simp)

end PosetLaws.ManyBits
