/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Computability.Primrec.List

/-!
# Primitive recursive operations on lists

For every primcodable type, `a ∈ l` is a primitive recursive relation: it is the bounded
existential `∃ b ∈ l, b = a` (Mathlib's `PrimrecRel.exists_mem_list`). The number of occurrences of
an element, `List.dropLast`, the literals `[f a]` and `[f a, g a]`, and the least entry are
primitive recursive; so are the sum and the product of a list if the addition and the
multiplication of its type are.

Two further operations read and list finite tables: `List.lookupPair l m` reads the two entries of
`l` whose positions are coded by `m`, the step of a recursion on codes built by pairing, and
`List.listsOver C L` lists all lists of length `L` with entries from `C`.

## Main statements

* `PrimrecRel.list_mem`, `PrimrecRel.forall_lt_comp`: membership, and a universal quantifier over
  the numbers below a primitive recursive bound.
* `Primrec.list_count`, `Primrec.list_dropLast`, `Primrec.list_singleton`, `Primrec.list_pair`,
  `Primrec.list_min?`, `Primrec.list_sum_of_add`, `Primrec.list_prod_of_mul`.
* `Primrec.list_lookupPair`, `Primrec.list_listsOver`; `List.mem_listsOver`.

## References

* `Mathlib/Computability/Primrec/List.lean`.
-/

@[expose] public section

variable {α β : Type*}

/-! ### Reading and listing tables -/

namespace List

/-- The two entries of a list at the positions `m.unpair.1` and `m.unpair.2`, if both exist. -/
def lookupPair (l : List α) (m : ℕ) : Option (α × α) :=
  l[m.unpair.1]?.bind fun s₁ => l[m.unpair.2]?.map fun s₂ => (s₁, s₂)

/-- `lookupPair` reads the two entries indexed by `Nat.unpair m` from a table of values. -/
theorem lookupPair_map_range (f : ℕ → α) {n m : ℕ} (h₁ : m.unpair.1 < n) (h₂ : m.unpair.2 < n) :
    ((List.range n).map f).lookupPair m = some (f m.unpair.1, f m.unpair.2) := by
  rw [lookupPair, getElem?_map, getElem?_range h₁, getElem?_map, getElem?_range h₂]
  rfl

/-- The lists of length `L` with entries from `C`. -/
def listsOver (C : List α) : ℕ → List (List α)
  | 0 => [[]]
  | L + 1 => (listsOver C L).flatMap fun t => C.map fun a => a :: t

/-- `listsOver C L` lists exactly the lists of length `L` with entries from `C`. -/
theorem mem_listsOver {C : List α} {L : ℕ} {t : List α} :
    t ∈ listsOver C L ↔ t.length = L ∧ ∀ a ∈ t, a ∈ C := by
  induction L generalizing t with
  | zero => simp +contextual [listsOver, List.length_eq_zero_iff]
  | succ L ih => cases t <;> simp [listsOver, ih, and_left_comm]

end List

variable [Primcodable α] [Primcodable β]

/-! ### Relations and bounded quantifiers -/

/-- Membership of an element in a list is a primitive recursive relation. -/
theorem PrimrecRel.list_mem : PrimrecRel fun (a : α) (l : List α) => a ∈ l := by
  classical
  exact (PrimrecRel.exists_mem_list (Primrec.eq (α := α))).swap.of_eq fun _ _ => by simp

/-- A universal quantifier bounded by a primitive recursive function preserves primitive
recursiveness (Mathlib's `PrimrecRel.forall_lt` has a parameter in `ℕ`). -/
theorem PrimrecRel.forall_lt_comp {f : α → ℕ} {R : α → ℕ → Prop} (hf : Primrec f)
    (hR : PrimrecRel R) : PrimrecPred fun a => ∀ x < f a, R a x :=
  (hR.swap.forall_mem_list.comp (Primrec.list_range.comp hf) Primrec.id).of_eq fun _ => by simp

namespace Primrec

/-! ### Operations on lists -/

/-- A one-element list literal of a primitive recursive function is primitive recursive. -/
theorem list_singleton {f : α → β} (hf : Primrec f) : Primrec fun a => [f a] :=
  list_cons.comp hf (const [])

/-- A two-element list literal of primitive recursive functions is primitive recursive. -/
theorem list_pair {f g : α → β} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => [f a, g a] :=
  list_cons.comp hf (list_singleton hg)

/-- The number of occurrences of an element in a list is primitive recursive. -/
theorem list_count [DecidableEq α] : Primrec₂ fun (l : List α) (a : α) => l.count a :=
  (list_length.comp₂ (PrimrecRel.listFilter Primrec.eq)).of_eq fun _ _ => by
    rw [List.count_eq_length_filter]
    rfl

/-- `List.dropLast` is primitive recursive. -/
theorem list_dropLast : Primrec (List.dropLast : List α → List α) :=
  (list_take.comp (nat_sub.comp list_length (const 1)) Primrec.id).of_eq fun l => by
    simp [List.dropLast_eq_take]

/-- The least entry of a list is primitive recursive when `min` is. -/
theorem list_min? [Min α] (h : Primrec₂ (min : α → α → α)) :
    Primrec (List.min? : List α → Option α) :=
  (list_casesOn Primrec.id (const none) (option_some.comp (list_foldl (snd.comp snd) (fst.comp snd)
    (h.comp (fst.comp snd) (snd.comp snd)).to₂)).to₂).of_eq fun l => by cases l <;> rfl

/-- The sum of a list is primitive recursive when the addition is. -/
theorem list_sum_of_add [Add α] [Zero α] (h : Primrec fun x : α × α => x.1 + x.2) :
    Primrec (List.sum : List α → α) :=
  (list_foldr Primrec.id (const 0) (h.comp snd).to₂).of_eq fun _ => rfl

/-- The product of a list is primitive recursive when the multiplication is. -/
theorem list_prod_of_mul [Mul α] [One α] (h : Primrec fun x : α × α => x.1 * x.2) :
    Primrec (List.prod : List α → α) :=
  (list_foldr Primrec.id (const 1) (h.comp snd).to₂).of_eq fun _ => rfl

/-- `List.lookupPair` is primitive recursive. -/
theorem list_lookupPair : Primrec₂ (List.lookupPair : List α → ℕ → Option (α × α)) := by
  have h1 : Primrec fun p : List α × ℕ => p.1[p.2.unpair.1]? :=
    list_getElem?.comp fst (fst.comp (unpair.comp snd))
  have h2 : Primrec₂ fun (p : List α × ℕ) (s₁ : α) =>
      p.1[p.2.unpair.2]?.map fun s₂ => (s₁, s₂) :=
    option_map (list_getElem?.comp (fst.comp fst) (snd.comp (unpair.comp (snd.comp fst))))
      ((snd.comp fst).pair snd).to₂
  exact (option_bind h1 h2).to₂

/-- The lists over a list of choices are primitive recursive in the choices and the length. -/
theorem list_listsOver : Primrec₂ (List.listsOver : List α → ℕ → List (List α)) :=
  (nat_rec (const [[]]) (list_flatMap (snd.comp snd) (list_map (fst.comp fst)
    (list_cons.comp snd (snd.comp fst)).to₂).to₂).to₂).of_eq fun C L => by
      induction L <;> simp [List.listsOver, *]

end Primrec
