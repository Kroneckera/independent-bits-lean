/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Patterns
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.UpperLower.Basic

/-!
# Posets with two rows

A poset *has two rows* (`HasTwoRows`) if its points can be divided into two chains such that no
point of the second chain (the upper row) lies below a point of the first one (the lower row). One
of the chains may be empty.

A finite poset with a least and a greatest point that contains neither the star `M₃` nor the
double diamond has two rows (`hasTwoRows_of_isEmpty_orderEmbedding`). The proof looks at the points
that are not comparable with all others. Without the double diamond there are a minimal one `a` and
a maximal one `b` with `a ≰ b`; the upper row consists of the points above `a`, and without the
star both rows are chains.

Source: *Monotone Functions of Independent Bits*, the chapter on the question when positive
correlation is enough.
-/

@[expose] public section

namespace PosetLaws.Laws

variable {Q : Type*}

/-- A poset **has two rows** if it is the union of an up-set and its complement, the upper and the
lower row, that are both chains. -/
def HasTwoRows (Q : Type*) [LE Q] : Prop :=
  ∃ R : Set Q, IsUpperSet R ∧ IsChain (· ≤ ·) R ∧ IsChain (· ≤ ·) Rᶜ

/-- A subset of a poset with two rows has two rows. -/
theorem HasTwoRows.of_orderEmbedding {P : Type*} [Preorder P] [Preorder Q] (h : HasTwoRows P)
    (φ : Q ↪o P) : HasTwoRows Q := by
  obtain ⟨R, hR, h1, h0⟩ := h
  refine ⟨φ ⁻¹' R, hR.preimage φ.monotone, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
  · simpa using h1 hx hy (φ.injective.ne hxy)
  · simpa using h0 hx hy (φ.injective.ne hxy)

/-- Three pairwise incomparable points of a bounded poset form a star with the bottom and the
top. -/
theorem nonempty_star_of_incomparable [PartialOrder Q] [BoundedOrder Q] {x y z : Q}
    (hxy : ¬x ≤ y ∧ ¬y ≤ x) (hxz : ¬x ≤ z ∧ ¬z ≤ x) (hyz : ¬y ≤ z ∧ ¬z ≤ y) :
    Nonempty (Mk 3 ↪o Q) := by
  have hbot : ∀ {a b : Q}, ¬a ≤ b → ⊥ < a := fun h => bot_lt_iff_ne_bot.2 fun h' => h (h' ▸ bot_le)
  have htop : ∀ {a b : Q}, ¬a ≤ b → b < ⊤ := fun h => lt_top_iff_ne_top.2 fun h' => h (h' ▸ le_top)
  refine ⟨Mk.orderEmbedding (c := ![x, y, z]) ((hbot hxy.1).trans (htop hxy.2)) ?_ ?_ ?_⟩
  · intro i
    fin_cases i
    exacts [hbot hxy.1, hbot hxy.2, hbot hxz.2]
  · intro i
    fin_cases i
    exacts [htop hxy.2, htop hxy.1, htop hxz.1]
  · intro i j h
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd h hxy.1, absurd h hxz.1, absurd h hxy.2, rfl, absurd h hyz.1,
      absurd h hxz.2, absurd h hyz.2, rfl]

/-- **Two rows**: a finite poset with a least and a greatest point that contains neither the star
`M₃` nor the double diamond has two rows. -/
theorem hasTwoRows_of_isEmpty_orderEmbedding [Finite Q] [PartialOrder Q] [BoundedOrder Q]
    (hM : IsEmpty (Mk 3 ↪o Q)) (hD : IsEmpty (DoubleDiamond ↪o Q)) : HasTwoRows Q := by
  -- the points that are incomparable with at least one other point
  let S : Set Q := {x | ∃ y, ¬x ≤ y ∧ ¬y ≤ x}
  have hSfin : S.Finite := Set.toFinite S
  have hstar : ∀ x y z : Q, ¬x ≤ y ∧ ¬y ≤ x → ¬x ≤ z ∧ ¬z ≤ x → ¬(¬y ≤ z ∧ ¬z ≤ y) :=
    fun x y z h1 h2 h3 => hM.elim (nonempty_star_of_incomparable h1 h2 h3).some
  rcases S.eq_empty_or_nonempty with hS | ⟨s, hs⟩
  · -- the poset is a chain
    refine ⟨∅, isUpperSet_empty, IsChain.empty, fun x _ y _ _ => ?_⟩
    by_contra! h
    exact (Set.eq_empty_iff_forall_notMem.1 hS) x ⟨y, h⟩
  -- a minimal and a maximal point of `S` that are not in order
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, Minimal (· ∈ S) a ∧ Maximal (· ∈ S) b ∧ ¬a ≤ b := by
    by_contra! hall
    obtain ⟨a, -, ha⟩ := hSfin.exists_le_minimal hs
    obtain ⟨y, hay⟩ := ha.prop
    obtain ⟨a', ha'y, ha'⟩ := hSfin.exists_le_minimal (show y ∈ S from ⟨a, hay.symm⟩)
    have haa' : ¬a ≤ a' := fun h => hay.1 (h.trans ha'y)
    have ha'a : ¬a' ≤ a := fun h => haa' (ha.le_of_le ha'.prop h)
    obtain ⟨b, -, hb⟩ := hSfin.exists_le_maximal hs
    obtain ⟨z, hbz⟩ := hb.prop
    obtain ⟨b', hzb', hb'⟩ := hSfin.exists_le_maximal (show z ∈ S from ⟨b, hbz.symm⟩)
    have hb'b : ¬b' ≤ b := fun h => hbz.2 (hzb'.trans h)
    have hbb' : ¬b ≤ b' := fun h => hb'b (hb.le_of_ge hb'.prop h)
    have hlt : ∀ x y z : Q, x ≤ y → x ≤ z → ¬y ≤ z → x < y := fun x y z h1 h2 h3 =>
      lt_of_le_of_ne h1 fun h => h3 (h ▸ h2)
    have h1 : ∀ x y : Q, ¬x ≤ y → ⊥ < x := fun x y h =>
      bot_lt_iff_ne_bot.2 fun h' => h (h' ▸ bot_le)
    have h2 : ∀ x y : Q, ¬x ≤ y → y < ⊤ := fun x y h =>
      lt_top_iff_ne_top.2 fun h' => h (h' ▸ le_top)
    have key : DoubleDiamond ↪o Q := DoubleDiamond.orderEmbedding (u := ⊥) (v := ⊤)
      (a := fun i => cond i a a') (b := fun j => cond j b b')
      (Bool.forall_bool.2 ⟨h1 a' a ha'a, h1 a a' haa'⟩)
      (Bool.forall_bool.2 ⟨Bool.forall_bool.2 ⟨hlt _ _ b (hall _ _ ha' hb') (hall _ _ ha' hb) hb'b,
          hlt _ _ b' (hall _ _ ha' hb) (hall _ _ ha' hb') hbb'⟩,
        Bool.forall_bool.2 ⟨hlt _ _ b (hall _ _ ha hb') (hall _ _ ha hb) hb'b,
          hlt _ _ b' (hall _ _ ha hb) (hall _ _ ha hb') hbb'⟩⟩)
      (Bool.forall_bool.2 ⟨h2 b b' hbb', h2 b' b hb'b⟩)
      (Bool.forall_bool.2 ⟨Bool.forall_bool.2 ⟨fun _ => rfl, fun h => absurd h ha'a⟩,
        Bool.forall_bool.2 ⟨fun h => absurd h haa', fun _ => rfl⟩⟩)
      (Bool.forall_bool.2 ⟨Bool.forall_bool.2 ⟨fun _ => rfl, fun h => absurd h hb'b⟩,
        Bool.forall_bool.2 ⟨fun h => absurd h hbb', fun _ => rfl⟩⟩)
    exact hD.elim key
  -- the upper row consists of the points above `a`
  refine ⟨Set.Ici a, IsUpperSet.Ici a, fun y hy y' hy' _ => ?_, fun x hx x' hx' _ => ?_⟩
  · by_contra! h
    have hb1 : ∀ w, a ≤ w → w ∈ S → ¬b ≤ w ∧ ¬w ≤ b := fun w haw hw =>
      ⟨fun hbw => hab (haw.trans (hb.le_of_ge hw hbw)), fun hwb => hab (haw.trans hwb)⟩
    exact hstar b y y' (hb1 y hy ⟨y', h⟩) (hb1 y' hy' ⟨y, h.symm⟩) h
  · by_contra! h
    have ha1 : ∀ w, ¬a ≤ w → w ∈ S → ¬a ≤ w ∧ ¬w ≤ a := fun w haw hw =>
      ⟨haw, fun hwa => haw (ha.le_of_le hw hwa)⟩
    exact hstar a x x' (ha1 x hx ⟨x', h⟩) (ha1 x' hx' ⟨x, h.symm⟩) h

end PosetLaws.Laws
