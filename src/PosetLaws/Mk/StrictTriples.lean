/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Basic
public import PosetLaws.Tools.LinearAlgebra.ParityTests
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Three copies: strict triples are independent on the receivers

Let `f` be an increasing map from the subsets of a finite set `C` to the star `Mₖ`. Fix a *profile*
`γ`: for every element `c` of `C` ("bit") the number `γ c` of the three sets `X, Y, Z` that contain
it. A *state* says in which set a bit with `γ c = 1` lies and from which set a bit with `γ c = 2` is
missing (`placed`). Put the values
in the row `⊤, 1, …, k, ⊥` (`rowIndex`). A state is *strict* if the value of `Z` comes first, that
of `X` next and that of `Y` last, and it is a *receiver* if `f X = ⊥` and `f Z = ⊤`.

An *arrow* passes bits from `X` to `Y` and then from `Y` to `Z`; modulo 2 its matrix is a tensor
product of one-bit matrices (`arrowSite`).

Statement in words (`linearIndependent_arrow`): modulo 2 the rows of the arrow matrix that belong
to the strict states, restricted to the receivers, are linearly independent. So there is an
injective map from the strict states to the receivers along arrows, and there are at most as many
strict states as receivers (`card_strict_le_card_receiver`).

The proof: the test of a strict state is its column of the *companion* matrix (`companionSite`).
Without the restriction to receivers the product of the two matrices only passes bits into the
first place (`arrowSite_mul_companionSite`), and a route through a state that is not a receiver
leads to a strict state whose first set has a smaller color. So the readings form a triangular
matrix with ones on the diagonal.
The mathematics is in *Monotone Functions of Independent Bits*, the chapter on proofs by counting.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset Module PosetLaws.Tools

variable {k : ℕ}

/-! ### One bit -/

/-- Whether a bit in the state `i` lies in the set at place `j`. The number `n` of sets that contain
the bit is fixed. If `n = 1`, the state is the place where the bit lies; if `n = 2`, it is the
place where the bit is missing; if `n = 0` or `n = 3`, the bit lies in no set or in all sets, and
the state has no meaning. -/
def inPlace (n : Fin 4) (i j : Fin 3) : Bool :=
  match n with
  | 0 => false
  | 1 => i = j
  | 2 => i ≠ j
  | 3 => true

/-- The one-bit matrix of an arrow, modulo 2: pass the bit from place `0` to place `1` or not, and
then from place `1` to place `2` or not. -/
def arrowSite (n : Fin 4) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  match n with
  | 0 => 1
  | 1 => !![1, 1, 1; 0, 1, 1; 0, 0, 1]
  | 2 => !![1, 0, 0; 1, 1, 0; 0, 1, 1]
  | 3 => 1

/-- The one-bit matrix of the companion, modulo 2: rotate the places `(b, y, t) ↦ (t, b, y)`, pass
the bit from place `2` to place `1` or not, and then from place `0` to place `2` or not. -/
def companionSite (n : Fin 4) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  match n with
  | 0 => 1
  | 1 => !![0, 1, 0; 0, 1, 1; 1, 0, 1]
  | 2 => !![1, 1, 1; 1, 0, 1; 1, 0, 0]
  | 3 => 1

/-- The one-bit matrix of two passes into place `0`, modulo 2. -/
def returnSite (n : Fin 4) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  match n with
  | 0 => 1
  | 1 => !![1, 0, 0; 1, 1, 0; 1, 0, 1]
  | 2 => !![1, 1, 1; 0, 1, 0; 0, 0, 1]
  | 3 => 1

/-- **An arrow followed by the companion only passes bits into the first place.** -/
theorem arrowSite_mul_companionSite (n : Fin 4) :
    arrowSite n * companionSite n = returnSite n := by
  revert n; decide

theorem returnSite_self (n : Fin 4) (i : Fin 3) : returnSite n i i = 1 := by
  revert n i; decide

/-- In an arrow the first set only loses bits and the third set only gains bits. -/
theorem inPlace_of_arrowSite_ne_zero {n : Fin 4} {i m : Fin 3}
    (h : arrowSite n i m ≠ 0) :
    (inPlace n m 0 → inPlace n i 0) ∧ (inPlace n i 2 → inPlace n m 2) := by
  revert m
  fin_cases n <;> fin_cases i <;> decide

/-- In the companion the first set goes into the second one, and the first set of the result comes
from the third one. -/
theorem inPlace_of_companionSite_ne_zero {n : Fin 4} {m i : Fin 3}
    (h : companionSite n m i ≠ 0) :
    (inPlace n m 0 → inPlace n i 1) ∧ (inPlace n i 0 → inPlace n m 2) := by
  revert i
  fin_cases n <;> fin_cases m <;> decide

/-- Two passes into the first place: a bit that has moved is new in the first set. -/
theorem inPlace_of_returnSite_ne_zero {n : Fin 4} {i j : Fin 3}
    (h : returnSite n i j ≠ 0) :
    (inPlace n i 0 → inPlace n j 0) ∧ (i ≠ j → ¬ inPlace n i 0 ∧ inPlace n j 0) := by
  revert j
  fin_cases n <;> fin_cases i <;> decide

/-! ### The row of the values -/

/-- The position of a value in the row `⊤, 1, …, k, ⊥`. -/
def rowIndex : Mk k → ℕ
  | .top => 0
  | .atom i => i.val + 1
  | .bot => k + 1

/-- A value that stands between two others in the row is a color. -/
theorem exists_eq_atom_of_rowIndex {x y z : Mk k} (hzx : rowIndex z < rowIndex x)
    (hxy : rowIndex x < rowIndex y) : ∃ i, x = .atom i := by
  rcases x with _ | i | _
  · rcases y with _ | j | _ <;> simp only [rowIndex] at hxy <;> omega
  · exact ⟨i, rfl⟩
  · exact absurd hzx (Nat.not_lt_zero _)

/-! ### States -/

variable {C : Type*} [Fintype C]

/-- The set at place `j` in the state `σ`. -/
def placed (γ : C → Fin 4) (σ : C → Fin 3) (j : Fin 3) : Finset C :=
  {c | inPlace (γ c) (σ c) j}

@[simp]
theorem mem_placed {γ : C → Fin 4} {σ : C → Fin 3} {j : Fin 3} {c : C} :
    c ∈ placed γ σ j ↔ inPlace (γ c) (σ c) j := by
  simp [placed]

variable (f : Finset C → Mk k) (γ : C → Fin 4)

/-- Strict states: in the row `⊤, 1, …, k, ⊥` the third set has the first value, the first set the
next one, and the second set the last one. -/
abbrev IsStrict (σ : C → Fin 3) : Prop :=
  rowIndex (f (placed γ σ 2)) < rowIndex (f (placed γ σ 0)) ∧
    rowIndex (f (placed γ σ 0)) < rowIndex (f (placed γ σ 1))

/-- Receivers: the first set is a bottom set and the third one a top set. -/
abbrev IsReceiver (σ : C → Fin 3) : Prop := f (placed γ σ 0) = .bot ∧ f (placed γ σ 2) = .top

/-- The arrow matrix modulo 2: the entry is `1` if an arrow leads from `σ` to `τ`. -/
def arrow (σ τ : C → Fin 3) : ZMod 2 := ∏ c, arrowSite (γ c) (σ c) (τ c)

/-- The companion matrix modulo 2. -/
def companionTest (τ σ : C → Fin 3) : ZMod 2 := ∏ c, companionSite (γ c) (τ c) (σ c)

variable {f γ}

/-- All routes: an arrow followed by the companion. -/
theorem sum_arrow_mul_companionTest [DecidableEq C] (σ σ' : C → Fin 3) :
    ∑ τ, arrow γ σ τ * companionTest γ τ σ' = ∏ c, returnSite (γ c) (σ c) (σ' c) := by
  simp only [← arrowSite_mul_companionSite, Matrix.mul_apply, Fintype.prod_sum, arrow,
    companionTest, prod_mul_distrib]

/-- **A missing route**: if a route between two strict states leads through a state that is not a
receiver, then the first set of the second strict state has a smaller color. -/
theorem rowIndex_lt_of_route (hf : Monotone f) {σ τ σ' : C → Fin 3} (hσ : IsStrict f γ σ)
    (hσ' : IsStrict f γ σ') (hτ : ¬ IsReceiver f γ τ)
    (h : arrow γ σ τ * companionTest γ τ σ' ≠ 0) :
    rowIndex (f (placed γ σ' 0)) < rowIndex (f (placed γ σ 0)) := by
  obtain ⟨hA, hC⟩ := mul_ne_zero_iff.1 h
  have hA := fun c => inPlace_of_arrowSite_ne_zero (prod_ne_zero_iff.1 hA c (mem_univ c))
  have hC := fun c => inPlace_of_companionSite_ne_zero (prod_ne_zero_iff.1 hC c (mem_univ c))
  have h1 : f (placed γ τ 0) ≤ f (placed γ σ 0) :=
    hf (monotone_filter_right _ fun c _ => (hA c).1)
  have h2 : f (placed γ σ 2) ≤ f (placed γ τ 2) :=
    hf (monotone_filter_right _ fun c _ => (hA c).2)
  have h3 : f (placed γ τ 0) ≤ f (placed γ σ' 1) :=
    hf (monotone_filter_right _ fun c _ => (hC c).1)
  have h4 : f (placed γ σ' 0) ≤ f (placed γ τ 2) :=
    hf (monotone_filter_right _ fun c _ => (hC c).2)
  obtain ⟨i, hi⟩ := exists_eq_atom_of_rowIndex hσ.1 hσ.2
  obtain ⟨j, hj⟩ := exists_eq_atom_of_rowIndex hσ'.1 hσ'.2
  obtain ⟨hs1, hs2⟩ := hσ
  obtain ⟨hs1', hs2'⟩ := hσ'
  rw [hi] at h1 hs1 ⊢
  rw [hj] at h4 hs2' ⊢
  by_cases hbot : f (placed γ τ 0) = .bot
  · -- the third set is not a top set: it has the color of `X'`, and `Z` has this color
    rcases (atom_le_iff _ _).1 h4 with h | h
    · rw [h, le_atom_iff] at h2
      rcases h2 with h2 | h2
      · rw [h2] at hs1
        simp only [rowIndex] at hs1
        omega
      · rwa [h2] at hs1
    · exact absurd ⟨hbot, h⟩ hτ
  · -- the first set is not a bottom set: it has the color of `X`, and `Y'` has this color
    rcases (le_atom_iff _ _).1 h1 with h | h
    · exact absurd h hbot
    · rw [h, atom_le_iff] at h3
      rcases h3 with h3 | h3
      · rwa [h3] at hs2'
      · rw [h3] at hs2'
        exact absurd hs2' (Nat.not_lt_zero _)

/-- **A route through any states** that moves something makes the first set larger. -/
theorem placed_zero_ssubset_of_prod_ne_zero {σ σ' : C → Fin 3}
    (h : ∏ c, returnSite (γ c) (σ c) (σ' c) ≠ 0) (hne : σ ≠ σ') :
    placed γ σ 0 ⊂ placed γ σ' 0 := by
  have h := fun c => inPlace_of_returnSite_ne_zero (prod_ne_zero_iff.1 h c (mem_univ c))
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
  refine ssubset_iff_of_subset (monotone_filter_right _ fun c _ => (h c).1) |>.2 ⟨c, ?_, ?_⟩
  · simpa [placed] using ((h c).2 hc).2
  · simpa [placed] using ((h c).2 hc).1

/-- **Strict states are independent on the receivers**: modulo 2 the rows of the arrow matrix that
belong to the strict states, restricted to the receivers, are linearly independent. -/
theorem linearIndependent_arrow (hf : Monotone f) (γ : C → Fin 4) :
    LinearIndependent (ZMod 2) fun (σ : {σ // IsStrict f γ σ}) (τ : {τ // IsReceiver f γ τ}) =>
      arrow γ σ.val τ.val := by
  classical
  -- the reading of the test of `σ'` by `σ`: all routes minus the missing ones
  have hread : ∀ σ σ' : C → Fin 3, ∑ τ : {τ // IsReceiver f γ τ},
      arrow γ σ τ.val * companionTest γ τ.val σ' = ∏ c, returnSite (γ c) (σ c) (σ' c) -
        ∑ τ with ¬ IsReceiver f γ τ, arrow γ σ τ * companionTest γ τ σ' := fun σ σ' => by
    rw [← sum_arrow_mul_companionTest, ← sum_filter_add_sum_filter_not _ (IsReceiver f γ),
      add_sub_cancel_right]
    exact (sum_subtype _ (by simp) fun τ => arrow γ σ τ * companionTest γ τ σ').symm
  refine linearIndependent_of_parity_tests (V := fun τ σ' => companionTest γ τ.val σ'.val)
    (ρ := fun σ => toLex (OrderDual.toDual (rowIndex (f (placed γ σ.val 0))),
      #(placed γ σ.val 0))) (fun σ => ?_) fun σ σ' hne h => ?_
  · rw [hread, sum_eq_zero, prod_eq_one, sub_zero]
    · exact fun c _ => returnSite_self _ _
    · intro τ hτ
      by_contra hne
      exact lt_irrefl _ (rowIndex_lt_of_route hf σ.property σ.property (mem_filter.1 hτ).2 hne)
  · rw [hread] at h
    rw [Prod.Lex.toLex_lt_toLex]
    by_cases hW : ∏ c, returnSite (γ c) (σ.val c) (σ'.val c) = 0
    · rw [hW, zero_sub, neg_ne_zero] at h
      obtain ⟨τ, hτ, hne⟩ := exists_ne_zero_of_sum_ne_zero h
      exact .inl (rowIndex_lt_of_route hf σ.property σ'.property (mem_filter.1 hτ).2 hne)
    · -- two colors, one below the other, are equal
      have hss := placed_zero_ssubset_of_prod_ne_zero hW fun h => hne (Subtype.ext h)
      obtain ⟨i, hi⟩ := exists_eq_atom_of_rowIndex σ.property.1 σ.property.2
      obtain ⟨j, hj⟩ := exists_eq_atom_of_rowIndex σ'.property.1 σ'.property.2
      have hij := hf hss.subset
      rw [hi, hj, Mk.atom_le_atom_iff] at hij
      exact .inr ⟨by rw [hi, hj, hij], card_lt_card hss⟩

/-- There are at most as many strict states as receivers. -/
theorem card_strict_le_card_receiver [DecidableEq C] (hf : Monotone f) (γ : C → Fin 4) :
    #{σ | IsStrict f γ σ} ≤ #{σ | IsReceiver f γ σ} := by
  have h := (linearIndependent_arrow hf γ).fintype_card_le_finrank
  rwa [finrank_fintype_fun_eq_card, Fintype.card_subtype, Fintype.card_subtype] at h

end PosetLaws.Mk
