/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.PolyList
public import PosetLaws.Undecidability.Moments.Statements

/-!
# Incidence degrees of moment polynomials

Moment polynomials are integer polynomials in the coordinates `k_S`, `S : Cube n`, given as syntax
(GUIDE.md §10.3; the arithmetic is in `Syntax/PolyList`).

* `PolyList.HasIncidence r P`: every monomial has nonempty factors, and the index `i` lies in
  exactly `r i` of them. A partition polynomial has the incidence vector `1`
  (`PolyList.isPartition_iff_hasIncidence`). Products add the incidence vectors
  (`PolyList.HasIncidence.mul`).
* It is decidable whether a polynomial is a partition polynomial
  (`PolyList.computablePred_isPartition`), and whether it has a given incidence degree.
* The value is continuous in the moment vector, so validity on a set is validity on its closure
  (`PolyList.valid_closure_iff`).
-/

@[expose] public section

namespace PosetLaws.PolyList

open Undecidability (Cube)

variable {n : ℕ}

/-! ### Incidence vectors -/

/-- Every monomial has nonempty factors, and index `i` lies in exactly `r i` of them, counted
with multiplicity. -/
def HasIncidence (r : Fin n → ℕ) (P : PolyList (Cube n)) : Prop :=
  ∀ t ∈ P, (∀ S ∈ t.2, ∃ i, S i = true) ∧ ∀ i, t.2.countP (· i) = r i

theorem isPartition_iff_hasIncidence (P : PolyList (Cube n)) :
    P.IsPartition ↔ P.HasIncidence fun _ => 1 :=
  Iff.rfl

theorem HasIncidence.hasIncidenceDegree {r : ℕ} {P : PolyList (Cube n)}
    (h : P.HasIncidence fun _ => r) : P.HasIncidenceDegree r := fun t ht => (h t ht).2

theorem HasIncidence.append {r : Fin n → ℕ} {P Q : PolyList (Cube n)} (hP : P.HasIncidence r)
    (hQ : Q.HasIncidence r) : HasIncidence r (P ++ Q) := fun t ht =>
  (List.mem_append.1 ht).elim (hP t) (hQ t)

theorem HasIncidence.flatMap {α : Type*} {r : Fin n → ℕ} {l : List α} {F : α → PolyList (Cube n)}
    (h : ∀ a ∈ l, (F a).HasIncidence r) : HasIncidence r (l.flatMap F) := fun t ht => by
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.1 ht
  exact h a ha t ht

theorem HasIncidence.smul {r : Fin n → ℕ} {P : PolyList (Cube n)} (hP : P.HasIncidence r) (c : ℤ) :
    (smul c P).HasIncidence r := fun t ht => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
  exact hP s hs

theorem HasIncidence.mul {r r' : Fin n → ℕ} {P Q : PolyList (Cube n)} (hP : P.HasIncidence r)
    (hQ : Q.HasIncidence r') : (mul P Q).HasIncidence (r + r') := fun t ht => by
  obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
  refine ⟨fun S hS => ?_, fun i => ?_⟩
  · rcases List.mem_append.1 hS with hS | hS
    exacts [(hP s hs).1 S hS, (hQ u hu).1 S hS]
  · simp only [List.countP_append, (hP s hs).2 i, (hQ u hu).2 i, Pi.add_apply]

/-! ### Computability -/

/-- Every index lies in exactly `r` factors, for every monomial: a decidable condition. -/
theorem primrecPred_hasIncidenceDegree (n r : ℕ) :
    PrimrecPred fun P : PolyList (Cube n) => P.HasIncidenceDegree r := by
  have hR : PrimrecRel fun (S : Cube n) (i : Fin n) => S i = true :=
    ⟨inferInstance, Primrec.dom_finite _⟩
  have hcount : PrimrecRel fun (i : Fin n) (l : List (Cube n)) => l.countP (· i) = r := by
    refine PrimrecRel.of_eq (r := fun (i : Fin n) (l : List (Cube n)) =>
      (l.filter fun S => S i = true).length = r)
      (Primrec.eq.comp (Primrec.list_length.comp (hR.listFilter.comp Primrec.snd Primrec.fst))
        (Primrec.const r)) fun i l => ?_
    simp [List.countP_eq_length_filter]
  have hall : PrimrecPred fun l : List (Cube n) => ∀ i, l.countP (· i) = r :=
    (hcount.forall_mem_list.comp (Primrec.const (List.finRange n)) Primrec.id).of_eq
      fun l => by simp
  exact (hall.comp Primrec.snd).forall_mem_list

/-- Being a partition polynomial is decidable. -/
theorem computablePred_isPartition (n : ℕ) :
    ComputablePred fun P : PolyList (Cube n) => P.IsPartition := by
  have hne : PrimrecPred fun S : Cube n => ∃ i, S i = true :=
    ⟨inferInstance, Primrec.dom_finite _⟩
  exact (((hne.forall_mem_list.comp Primrec.snd).forall_mem_list.and
    (primrecPred_hasIncidenceDegree n 1)).of_eq fun P => by
      simp only [IsPartition, HasIncidenceDegree, forall_and]).computablePred

/-! ### Continuity and closures -/

/-- Validity on a set is validity on its closure. -/
theorem valid_closure_iff (P : PolyList (Cube n)) (K : Set (Cube n → ℝ)) :
    P.Valid (closure K) ↔ P.Valid K :=
  ⟨fun h k hk => h k (subset_closure hk), fun h =>
    (isClosed_le continuous_const P.continuous_eval).closure_subset_iff.2 h⟩

theorem Valid.mono {P : PolyList (Cube n)} {K K' : Set (Cube n → ℝ)} (h : P.Valid K')
    (hK : K ⊆ K') : P.Valid K := fun k hk => h k (hK hk)

end PosetLaws.PolyList
