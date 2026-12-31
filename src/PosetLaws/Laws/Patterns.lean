/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Basic
public import PosetLaws.Tools.Order.RankOrder
public import Mathlib.Tactic.DeriveFintype

/-!
# The double diamond, the towers, and the containment of patterns

* `DoubleDiamond`: six points, a bottom, two incomparable points `lower i`, two incomparable points
  `upper j` with `lower i < upper j` for all `i, j`, and a top.
* `Tower k`: `k` diamonds, one on top of the other, with the points `node 0 < ⋯ < node k` and on
  every level `i` two incomparable points `side i e` between `node i` and `node (i + 1)`.

A poset `P` *contains* a pattern `Q` if some points of `P`, with the order of `P`, form a copy of
`Q`, that is, if there is an order embedding `Q ↪o P`. Copies of the star `Mₖ`, of the double
diamond and of the towers are described by their points (`Mk.orderEmbedding`,
`DoubleDiamond.orderEmbedding`, `Tower.orderEmbedding`).

Source: *Monotone Functions of Independent Bits*, the chapters on the laws that independent bits
produce and on the question when positive correlation is enough.
-/

@[expose] public section

namespace PosetLaws

/-! ### The double diamond -/

/-- The **double diamond**: a bottom, two incomparable points `lower i`, above them two
incomparable points `upper j`, and a top. -/
inductive DoubleDiamond
  /-- The bottom. -/
  | bot
  /-- The two points of the lower diamond. -/
  | lower (i : Bool)
  /-- The two points of the upper diamond. -/
  | upper (j : Bool)
  /-- The top. -/
  | top
  deriving DecidableEq, Fintype

namespace DoubleDiamond

/-- The level of a point of the double diamond. -/
def rank : DoubleDiamond → ℕ
  | bot => 0
  | lower _ => 1
  | upper _ => 2
  | top => 3

/-- The order of the double diamond: a point lies below all points of higher level. -/
instance : PartialOrder DoubleDiamond := PartialOrder.ofRank rank

/-- Unfolding of the order. -/
theorem le_iff {x y : DoubleDiamond} : x ≤ y ↔ x = y ∨ x.rank < y.rank := Iff.rfl

instance : DecidableLE DoubleDiamond := fun x y =>
  inferInstanceAs (Decidable (x = y ∨ x.rank < y.rank))

instance : DecidableLT DoubleDiamond := decidableLTOfDecidableLE

/-- The double diamond carries the full σ-algebra. -/
instance : MeasurableSpace DoubleDiamond := ⊤

/-- A sum over the double diamond. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (g : DoubleDiamond → M) :
    ∑ x, g x = g bot + (g (lower false) + g (lower true)) +
      (g (upper false) + g (upper true)) + g top := by
  have h : (Finset.univ : Finset DoubleDiamond) =
      {bot, lower false, lower true, upper false, upper true, top} := by decide
  rw [h]
  simp [add_assoc]

/-- A copy of the double diamond in a poset. -/
def orderEmbedding {P : Type*} [PartialOrder P] {u v : P} {a b : Bool → P} (hu : ∀ i, u < a i)
    (hab : ∀ i j, a i < b j) (hv : ∀ j, b j < v) (ha : ∀ i j, a i ≤ a j → i = j)
    (hb : ∀ i j, b i ≤ b j → i = j) : DoubleDiamond ↪o P :=
  OrderEmbedding.ofRank (r := rank) (fun _ _ => le_iff)
    (fun x => match x with
      | bot => u
      | lower i => a i
      | upper j => b j
      | top => v)
    (by
      have h1 : ∀ j, u < b j := fun j => (hu true).trans (hab true j)
      have h2 : ∀ i, a i < v := fun i => (hab i true).trans (hv true)
      rintro (_ | i | i | _) (_ | j | j | _) h <;> simp only [rank] at h <;>
        first
          | omega
          | exact hu _
          | exact hab _ _
          | exact hv _
          | exact h1 _
          | exact h2 _
          | exact (h1 true).trans (hv true))
    (by
      rintro (_ | i | i | _) (_ | j | j | _) h hle <;> simp only [rank] at h <;>
        first
          | rfl
          | omega
          | exact congrArg lower (ha _ _ hle)
          | exact congrArg upper (hb _ _ hle))

end DoubleDiamond

/-! ### The towers -/

/-- The **tower** of `k` diamonds: the points `node 0 < ⋯ < node k`, and on every level `i` two
incomparable points `side i e` between `node i` and `node (i + 1)`. -/
inductive Tower (k : ℕ)
  /-- The points between the diamonds, the bottom and the top. -/
  | node (i : Fin (k + 1))
  /-- The two sides of the diamond of the level `i`. -/
  | side (i : Fin k) (e : Bool)
  deriving DecidableEq, Fintype

namespace Tower

variable {k : ℕ}

/-- The height of a point of the tower. -/
def rank : Tower k → ℕ
  | node i => 2 * i
  | side i _ => 2 * i + 1

/-- The order of the tower: a point lies below all higher points. -/
instance : PartialOrder (Tower k) := PartialOrder.ofRank rank

/-- Unfolding of the order. -/
theorem le_iff {x y : Tower k} : x ≤ y ↔ x = y ∨ x.rank < y.rank := Iff.rfl

instance : DecidableLE (Tower k) := fun x y =>
  inferInstanceAs (Decidable (x = y ∨ x.rank < y.rank))

instance : DecidableLT (Tower k) := decidableLTOfDecidableLE

/-- The tower carries the full σ-algebra. -/
instance : MeasurableSpace (Tower k) := ⊤

/-- A copy of the tower in a poset: points `z 0, …, z k` and pairs `a i e` of incomparable points
with `z i < a i e < z (i + 1)`. -/
def orderEmbedding {P : Type*} [PartialOrder P] (z : Fin (k + 1) → P) (a : Fin k → Bool → P)
    (hza : ∀ i e, z i.castSucc < a i e) (haz : ∀ i e, a i e < z i.succ)
    (ha : ∀ i e e', a i e ≤ a i e' → e = e') : Tower k ↪o P :=
  have hz : StrictMono z := Fin.strictMono_iff_lt_succ.2 fun i => (hza i true).trans (haz i true)
  OrderEmbedding.ofRank (r := rank) (fun _ _ => le_iff)
    (fun x => match x with
      | node i => z i
      | side i e => a i e)
    (by
      rintro (i | ⟨i, e⟩) (j | ⟨j, e'⟩) h <;> simp only [rank] at h
      · exact hz (by omega)
      · refine (hz.monotone (show i ≤ j.castSucc from ?_)).trans_lt (hza j e')
        simp only [Fin.le_def, Fin.val_castSucc]
        omega
      · exact (haz i e).trans_le (hz.monotone (by simp only [Fin.le_def, Fin.val_succ]; omega))
      · refine ((haz i e).trans_le (hz.monotone (show i.succ ≤ j.castSucc from ?_))).trans
          (hza j e')
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        omega)
    (by
      rintro (i | ⟨i, e⟩) (j | ⟨j, e'⟩) h hle <;> simp only [rank] at h
      · exact congrArg node (Fin.ext (by omega))
      · omega
      · omega
      · obtain rfl : i = j := Fin.ext (by omega)
        exact congrArg (side i) (ha i e e' hle))

end Tower

/-! ### Copies of the star -/

/-- A copy of the star `Mₖ` in a poset: pairwise incomparable points `c i` between `u` and `v`. -/
def Mk.orderEmbedding {P : Type*} [PartialOrder P] {k : ℕ} {u v : P} {c : Fin k → P} (huv : u < v)
    (hu : ∀ i, u < c i) (hv : ∀ i, c i < v) (hc : ∀ i j, c i ≤ c j → i = j) : Mk k ↪o P :=
  OrderEmbedding.ofMapLEIff
    (fun x => match x with
      | bot => u
      | atom i => c i
      | top => v)
    (by
      rintro (_ | i | _) (_ | j | _) <;> simp only [Mk.le_def, reduceCtorEq, or_false, or_true,
        false_or, iff_true, iff_false, le_refl, atom.injEq]
      exacts [(hu j).le, huv.le, (hu i).not_ge, ⟨hc i j, fun h => h ▸ le_rfl⟩, (hv i).le,
        huv.not_ge, (hv j).not_ge])

end PosetLaws
