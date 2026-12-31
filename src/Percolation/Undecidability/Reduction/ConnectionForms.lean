/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.LinForm
public import PosetLaws.Syntax.PolyList
public import Percolation.Tools.Combinatorics.PartitionList
public import Percolation.Undecidability.Defs

/-!
# Polynomials in the probabilities of connection events

A *connection event* of the terminals `0, …, n - 1` is given by a finite list `l` of pairs of
numbers: it occurs if for every pair `(a, b)` of the list the terminals `a` and `b` are joined
(`connEvent n l`). So `l ++ l'` stands for the intersection of the events of `l` and `l'`, and the
empty list for the sure event. The explicit reductions of this chapter write their instances as
integer polynomials `PolyList (List (ℕ × ℕ))` and linear forms `LinForm (List (ℕ × ℕ))` in the
probabilities of connection events (`connReading μ`).

Such a polynomial is also a polynomial in the masses of the partitions of the terminals, because
the probability of an event is a sum of masses. This translation is an executable function:

* `connPoly n l`, `connForm n l`: the sum of the masses of the partitions in `connEvent n l`;
* `toMassPoly n Q`, `toMassForm n L`: the polynomial and the linear form in the masses
  (`eval_toMassPoly`, `eval_toMassForm`), of at most the same degree (`degree_toMassPoly_le`);
* `primrec_toMassPoly`, `primrec_toMassForm`: they are primitive recursive.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions Percolation.Codes
open PosetLaws

namespace Percolation

variable {n : ℕ}

/-! ### Connection events -/

/-- **The connection event** of a list of pairs of numbers: for every pair `(a, b)` of the list the
terminals `a` and `b` lie in one block. Pairs with a number that is not less than `n` are
ignored. -/
def connEvent (n : ℕ) (l : List (ℕ × ℕ)) : Set (Setoid (Fin n)) :=
  {π | ∀ e ∈ l, ∀ (h₁ : e.1 < n) (h₂ : e.2 < n), π ⟨e.1, h₁⟩ ⟨e.2, h₂⟩}

/-- Membership in a connection event. -/
theorem mem_connEvent {l : List (ℕ × ℕ)} {π : Setoid (Fin n)} : π ∈ connEvent n l ↔
    ∀ e ∈ l, ∀ (h₁ : e.1 < n) (h₂ : e.2 < n), π ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ :=
  Iff.rfl

instance (l : List (ℕ × ℕ)) (k : List ℕ) : Decidable (Setoid.ofList n k ∈ connEvent n l) :=
  inferInstanceAs (Decidable (∀ e ∈ l, ∀ (h₁ : e.1 < n) (h₂ : e.2 < n),
    Setoid.ofList n k ⟨e.1, h₁⟩ ⟨e.2, h₂⟩))

/-- The event of the empty list is sure. -/
@[simp]
theorem connEvent_nil : connEvent n [] = Set.univ := by
  simp [connEvent]

/-- The event of a concatenation is the intersection of the events. -/
theorem connEvent_append (l l' : List (ℕ × ℕ)) :
    connEvent n (l ++ l') = connEvent n l ∩ connEvent n l' := by
  ext π
  simp only [connEvent, List.forall_mem_append, Set.mem_ofPred_eq, Set.mem_inter_iff]

/-- Connection events are increasing. -/
theorem isUpperSet_connEvent (l : List (ℕ × ℕ)) : IsUpperSet (connEvent n l) :=
  fun _ _ h hπ e he h₁ h₂ => h (hπ e he h₁ h₂)

/-- The probabilities of the connection events under a law of the partitions of `n` terminals. -/
noncomputable def connReading (μ : Setoid (Fin n) → ℝ) (l : List (ℕ × ℕ)) : ℝ :=
  lawProb μ (connEvent n l)

/-- Unfolding of `connReading`. -/
theorem connReading_def (μ : Setoid (Fin n) → ℝ) (l : List (ℕ × ℕ)) :
    connReading μ l = lawProb μ (connEvent n l) :=
  rfl

/-! ### Executable sums of masses -/

section Lists

variable (E : Set (Setoid (Fin n))) [∀ l, Decidable (Setoid.ofList n l ∈ E)]

/-- The probability of an event is the sum of the masses over the executable list of its
partitions. -/
theorem sum_map_finListOf (μ : Setoid (Fin n) → ℝ) :
    ((Setoid.finListOf E).map μ).sum = lawProb μ E := by
  classical
  rw [← List.sum_toFinset _ (Setoid.nodup_finListOf E), lawProb_def]
  simp only [Set.indicator_apply]
  rw [← sum_filter]
  exact sum_congr (by ext π; simp) fun _ _ => rfl

end Lists

/-- The polynomial `∑ π` over the partitions `π` in a connection event. -/
def connPoly (n : ℕ) (l : List (ℕ × ℕ)) : PolyList (Setoid (Fin n)) :=
  (Setoid.finListOf (connEvent n l)).map fun π => (1, [π])

/-- The linear form `∑ π` over the partitions `π` in a connection event. -/
def connForm (n : ℕ) (l : List (ℕ × ℕ)) : LinForm (Setoid (Fin n)) :=
  (Setoid.finListOf (connEvent n l)).map fun π => (π, 1)

/-- The value of `connPoly` is the probability of the event. -/
@[simp]
theorem eval_connPoly (l : List (ℕ × ℕ)) (μ : Setoid (Fin n) → ℝ) :
    (connPoly n l).eval μ = connReading μ l := by
  rw [connReading, ← sum_map_finListOf, connPoly, PolyList.eval, List.map_map]
  simp [Function.comp_def]

/-- The value of `connForm` is the probability of the event. -/
@[simp]
theorem eval_connForm (l : List (ℕ × ℕ)) (μ : Setoid (Fin n) → ℝ) :
    (connForm n l).eval μ = connReading μ l := by
  rw [connReading, ← sum_map_finListOf, connForm, LinForm.eval, List.map_map]
  simp [Function.comp_def]

/-- The degree of `connPoly` is at most `1`. -/
theorem degree_connPoly_le (l : List (ℕ × ℕ)) : (connPoly n l).degree ≤ 1 :=
  PolyList.degree_le_iff.2 fun m hm => by
    obtain ⟨π, -, rfl⟩ := List.mem_map.1 hm
    exact le_rfl

/-- The form of a connection event has nonnegative coefficients. -/
theorem nonneg_of_mem_connForm {l : List (ℕ × ℕ)} {t : Setoid (Fin n) × ℤ}
    (ht : t ∈ connForm n l) : 0 ≤ t.2 := by
  obtain ⟨π, -, rfl⟩ := List.mem_map.1 ht
  exact zero_le_one

/-! ### The translation -/

/-- **The translation of a polynomial** in the probabilities of connection events into a polynomial
in the masses of the partitions of `n` terminals. -/
def toMassPoly (n : ℕ) (Q : PolyList (List (ℕ × ℕ))) : PolyList (Setoid (Fin n)) :=
  Q.subst (connPoly n)

/-- **The translation of a linear form** in the probabilities of connection events into a linear
form in the masses of the partitions of `n` terminals. -/
def toMassForm (n : ℕ) (L : LinForm (List (ℕ × ℕ))) : LinForm (Setoid (Fin n)) :=
  L.flatMap fun t => (connForm n t.1).smul t.2

/-- The value of the translation of a polynomial. -/
@[simp]
theorem eval_toMassPoly (Q : PolyList (List (ℕ × ℕ))) (μ : Setoid (Fin n) → ℝ) :
    (toMassPoly n Q).eval μ = Q.eval (connReading μ) := by
  simp [toMassPoly]

/-- The value of the translation of a linear form. -/
@[simp]
theorem eval_toMassForm (L : LinForm (List (ℕ × ℕ))) (μ : Setoid (Fin n) → ℝ) :
    (toMassForm n L).eval μ = L.eval (connReading μ) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    have h : toMassForm n (t :: L) = (connForm n t.1).smul t.2 ++ toMassForm n L :=
      List.flatMap_cons
    rw [h, LinForm.eval_append, ih, LinForm.eval_smul, eval_connForm, LinForm.eval_cons]

/-- The degree does not grow. -/
theorem degree_toMassPoly_le (n : ℕ) (Q : PolyList (List (ℕ × ℕ))) :
    (toMassPoly n Q).degree ≤ Q.degree :=
  (PolyList.degree_subst_le degree_connPoly_le Q).trans_eq (mul_one _)

/-- A linear form with nonnegative coefficients has a translation with nonnegative coefficients. -/
theorem nonneg_of_mem_toMassForm {L : LinForm (List (ℕ × ℕ))} (hL : ∀ t ∈ L, 0 ≤ t.2)
    {t : Setoid (Fin n) × ℤ} (ht : t ∈ toMassForm n L) : 0 ≤ t.2 := by
  obtain ⟨s, hs, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
  exact mul_nonneg (hL s hs) (nonneg_of_mem_connForm hr)

/-! ### Computability -/

section Primrec

/-- The pairs of terminals that are not joined in a partition. -/
private noncomputable def separatedPairs (π : Setoid (Fin n)) : List (ℕ × ℕ) := by
  classical exact (((univ : Finset (Fin n × Fin n)).filter fun e => ¬π e.1 e.2).toList.map
    fun e => ((e.1 : ℕ), (e.2 : ℕ)))

private theorem mem_connEvent_iff_separatedPairs {l : List (ℕ × ℕ)} {π : Setoid (Fin n)} :
    π ∈ connEvent n l ↔ ∀ e ∈ l, e ∉ separatedPairs π := by
  classical
  refine forall₂_congr fun e _ => ?_
  simp only [separatedPairs, List.mem_map, mem_toList, mem_filter, mem_univ, true_and, not_exists,
    not_and, Prod.forall]
  constructor
  · rintro h a b hab rfl
    exact hab (h a.isLt b.isLt)
  · intro h h₁ h₂
    by_contra hπ
    exact h ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ hπ rfl

/-- The partitions in a connection event, as a list, are primitive recursive in the event. -/
theorem primrec_finListOf_connEvent :
    Primrec fun l : List (ℕ × ℕ) => Setoid.finListOf (connEvent n l) := by
  classical
  have h₁ : PrimrecRel fun (e : ℕ × ℕ) (π : Setoid (Fin n)) => e ∉ separatedPairs π := by
    refine PrimrecPred.not ?_
    have h₂ : PrimrecRel fun e e' : ℕ × ℕ => e = e' := Primrec.eq
    exact (h₂.exists_mem_list.comp ((Primrec.dom_finite separatedPairs).comp Primrec.snd)
      Primrec.fst).of_eq fun _ => by simp
  have h₃ : PrimrecRel fun (π : Setoid (Fin n)) (l : List (ℕ × ℕ)) => π ∈ connEvent n l :=
    (h₁.forall_mem_list.comp Primrec.snd Primrec.fst).of_eq fun _ =>
      mem_connEvent_iff_separatedPairs.symm
  refine (h₃.listFilter.comp (.const (Setoid.finList n)) .id).of_eq fun l => ?_
  simp only [Setoid.finList, Setoid.finListOf, List.filter_map, List.filter_filter, id]
  congr 2
  funext f
  simp

/-- **The translation of polynomials is primitive recursive.** -/
@[fun_prop]
theorem primrec_toMassPoly {α : Type*} [Primcodable α] {Q : α → PolyList (List (ℕ × ℕ))}
    (hQ : Primrec Q) : Primrec fun a => toMassPoly n (Q a) := by
  have h : Primrec fun y : α × List (ℕ × ℕ) => connPoly n y.2 :=
    Primrec.fun_listMap (primrec_finListOf_connEvent.comp Primrec.snd) (by primrec)
  unfold toMassPoly
  exact PolyList.primrec_subst h hQ

/-- **The translation of linear forms is primitive recursive.** -/
@[fun_prop]
theorem primrec_toMassForm {α : Type*} [Primcodable α] {L : α → LinForm (List (ℕ × ℕ))}
    (hL : Primrec L) : Primrec fun a => toMassForm n (L a) := by
  have h : Primrec fun y : α × (List (ℕ × ℕ) × ℤ) => connForm n y.2.1 :=
    Primrec.fun_listMap (primrec_finListOf_connEvent.comp (Primrec.fst.comp Primrec.snd))
      (by primrec)
  unfold toMassForm
  exact Primrec.list_flatMap hL (LinForm.primrec₂_smul.comp (by primrec) h)

end Primrec

end Percolation
