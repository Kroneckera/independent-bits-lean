/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Basic
public import PosetLaws.Tools.LinearAlgebra.GreedyScan
public import PosetLaws.Tools.Order.BooleanZeta
public import Mathlib.Algebra.Field.ZMod

/-!
# Red, green and spent pairs

Let `f` be an increasing map from the subsets of a finite set to the star `M₃` with the colors
`0, 1, 2`. The pairs `u = (u₁, u₂)` of sets with the same intersection and the same union form a
*face* (`face`). On a face `u` lies below `v` if `v₂ ⊆ u₂`. A pair `u` *sees* a pair `q` with values
`(⊤, ⊥)` if the number of pairs between `u` and `q` whose second set is a bottom set is odd
(`sees`, `sees_eq_card_pairs`).

The *short list* of a face are the pairs with values `(⊥, color 2)`, the *long list* are these pairs
and the pairs with two colors in increasing order. Go through the pairs `q` with values `(⊤, ⊥)` of
a face in some fixed order, given by an injective `key`. The pair `q` is *red* (`IsRed`) if its
short column, the vector modulo 2 that says which pairs of the short list see `q`, is not a sum of
short columns of earlier pairs, *green* (`IsGreen`) if its long column is a sum of long columns of
earlier pairs, and *spent* (`IsSpent`) if it is neither red nor green.

Statements in words:
* the short columns of the red pairs of a face are linearly independent
  (`linearIndepOn_shortColumn_isRed`), and so are the long columns of the red and the spent pairs
  (`linearIndepOn_longColumn_isRed_or_isSpent`); the long column of a green pair is a sum of these
  (`longColumn_mem_span`); no pair is red and green (`IsRed.not_isGreen`);
* the pairs with values `(⊤, ⊥)` of a face are at most as many as its red pairs, green pairs and
  pairs with two colors in increasing order together (`card_topBot_le`);
* three facts on the numbers `sees f u q`: `sees_of_snd_eq_bot`, `sees_eq_card_color`,
  `sum_sees_eq_zero`.

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on proofs by counting.
-/

@[expose] public section

namespace PosetLaws.M3

open Finset Submodule PosetLaws.Mk PosetLaws.Tools

variable {C : Type*} [DecidableEq C]

/-! ### Faces -/

/-- The face of a pair of sets, given by its intersection and its union. -/
def face (q : Finset C × Finset C) : Finset C × Finset C := (q.1 ∩ q.2, q.1 ∪ q.2)

/-- On a face the second set determines the pair. -/
theorem eq_of_face_eq {u q : Finset C × Finset C} (h : face u = face q) (h2 : u.2 = q.2) :
    u = q := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨q1, q2⟩ := q
  obtain rfl : u2 = q2 := h2
  obtain ⟨h, h'⟩ := Prod.mk.inj h
  refine Prod.ext (Finset.ext fun c => ?_) rfl
  have h := Finset.ext_iff.1 h c
  have h' := Finset.ext_iff.1 h' c
  simp only [mem_inter, mem_union] at h h'
  tauto

/-- On a face the order of the first sets is the opposite of the order of the second sets. -/
theorem fst_subset_iff {u v : Finset C × Finset C} (h : face u = face v) :
    u.1 ⊆ v.1 ↔ v.2 ⊆ u.2 := by
  have h1 := Finset.ext_iff.1 (congrArg Prod.fst h)
  have h2 := Finset.ext_iff.1 (congrArg Prod.snd h)
  simp only [face, mem_inter, mem_union] at h1 h2
  refine forall_congr' fun c => ?_
  have h1 := h1 c
  have h2 := h2 c
  tauto

/-- Exchanging the two sets of a pair does not change the face. -/
theorem face_swap (q : Finset C × Finset C) : face q.swap = face q :=
  Prod.ext (inter_comm _ _) (union_comm _ _)

/-- An interval of sets, with the inclusion. -/
theorem mem_Icc_iff_subset {a b y : Finset C} : y ∈ Icc a b ↔ a ⊆ y ∧ y ⊆ b := mem_Icc

/-- The second sets of the pairs of a face are all sets between the intersection and the union. -/
theorem sum_face_snd [Fintype C] {R : Type*} [AddCommMonoid R] (Φ : Finset C × Finset C)
    (g : Finset C → R) : ∑ u with face u = Φ, g u.2 = ∑ y ∈ Icc Φ.1 Φ.2, g y := by
  refine sum_nbij' (fun u => u.2) (fun y => (Φ.2 \ y ∪ Φ.1, y)) (fun u hu => ?_) (fun y hy => ?_)
    (fun u hu => ?_) (fun _ _ => rfl) fun _ _ => rfl
  · obtain rfl := (mem_filter.1 hu).2
    exact mem_Icc_iff_subset.2 ⟨inter_subset_right, subset_union_right⟩
  · obtain ⟨h1, h2⟩ := mem_Icc_iff_subset.1 hy
    refine mem_filter.2 ⟨mem_univ _, Prod.ext (Finset.ext fun c => ?_) (Finset.ext fun c => ?_)⟩ <;>
      have h1 := @h1 c <;> have h2 := @h2 c <;>
      simp only [face, mem_inter, mem_union, mem_sdiff] <;> tauto
  · obtain rfl := (mem_filter.1 hu).2
    refine Prod.ext (Finset.ext fun c => ?_) rfl
    simp only [face, mem_inter, mem_union, mem_sdiff]
    tauto

/-- **An interval of sets** has an even number of elements unless its ends are equal. -/
theorem natCast_card_Icc (a b : Finset C) : (#(Icc a b) : ZMod 2) = if a = b then 1 else 0 := by
  simpa [show (-1 : ZMod 2) = 1 from rfl] using sum_Icc_neg_one_pow_card_sdiff (R := ZMod 2) a b

/-! ### Who sees whom -/

variable {f : Finset C → Mk 3}

/-- The parity of the number of sets between `q₂` and `u₂` that are bottom sets. If `u` and `q` are
pairs of one face, these are the second sets of the pairs between `u` and `q`
(`sees_eq_card_pairs`). -/
def sees (f : Finset C → Mk 3) (u q : Finset C × Finset C) : ZMod 2 :=
  #{b ∈ Icc q.2 u.2 | f b = .bot}

/-- For two pairs of one face `sees f u q` is the parity of the number of pairs between `u` and `q`
whose second set is a bottom set. -/
theorem sees_eq_card_pairs [Fintype C] {u q : Finset C × Finset C} (h : face u = face q) :
    sees f u q =
      #{w | face w = face q ∧ u.1 ⊆ w.1 ∧ w.1 ⊆ q.1 ∧ f w.2 = .bot} := by
  have key : ∀ w, face w = face q → (u.1 ⊆ w.1 ∧ w.1 ⊆ q.1 ∧ f w.2 = .bot ↔
      (q.2 ⊆ w.2 ∧ w.2 ⊆ u.2) ∧ f w.2 = .bot) := fun w hw => by
    rw [fst_subset_iff (h.trans hw.symm), fst_subset_iff hw]
    tauto
  rw [← filter_filter, filter_congr fun w hw => key w (mem_filter.1 hw).2, ← sum_boole,
    sum_face_snd (face q) fun y => if (q.2 ⊆ y ∧ y ⊆ u.2) ∧ f y = .bot then (1 : ZMod 2) else 0,
    sum_boole, sees]
  congr 2
  ext b
  simp only [mem_filter, mem_Icc_iff_subset]
  refine ⟨fun hb => ⟨⟨?_, ?_⟩, hb⟩, And.right⟩
  · exact inter_subset_right.trans hb.1.1
  · exact hb.1.2.trans ((congrArg Prod.snd h).subset.trans' subset_union_right)

/-- **A pair whose second set is a bottom set** sees only itself. -/
theorem sees_of_snd_eq_bot (hf : Monotone f) {u q : Finset C × Finset C} (h : face u = face q)
    (hu : f u.2 = .bot) : sees f u q = if u = q then 1 else 0 := by
  rw [sees, filter_true_of_mem fun b hb =>
    (le_bot_iff' _).1 (hu ▸ hf (mem_Icc_iff_subset.1 hb).2), natCast_card_Icc]
  exact if_congr ⟨fun h' => eq_of_face_eq h h'.symm, fun h' => h' ▸ rfl⟩ rfl rfl

/-- **Counting the color instead of the bottom**: a pair `v` with values `(⊥, color 2)` sees `q` if
the number of sets of color `2` between the second sets is odd. -/
theorem sees_eq_card_color (hf : Monotone f) {v q : Finset C × Finset C} (hv : f v.2 = .atom 2)
    (hq : f q.2 = .bot) : sees f v q = #{b ∈ Icc q.2 v.2 | f b = .atom 2} := by
  have h : (#{b ∈ Icc q.2 v.2 | f b = .bot} : ZMod 2) + #{b ∈ Icc q.2 v.2 | f b = .atom 2} =
      #(Icc q.2 v.2) := by
    rw [← Nat.cast_add, ← card_union_of_disjoint (disjoint_filter.2 fun b _ h h' => by
      rw [h] at h'; exact absurd h' (by decide)), ← filter_or,
      filter_true_of_mem fun b hb => (le_atom_iff _ _).1 (hv ▸ hf (mem_Icc_iff_subset.1 hb).2)]
  have hne : q.2 ≠ v.2 := fun h' => by
    rw [h', hv] at hq
    exact absurd hq (by decide)
  rw [natCast_card_Icc, ite_eq_right hne] at h
  exact CharTwo.add_eq_zero.1 h

/-- **All pairs below `v`**: if the first set of `v` is not a bottom set, then the number of pairs
`u ≤ v` of the face that see `q` is even. -/
theorem sum_sees_eq_zero [Fintype C] (hf : Monotone f) {v q : Finset C × Finset C}
    (h : face v = face q) (hv : f v.1 ≠ .bot) :
    ∑ u with face u = face v ∧ v.2 ⊆ u.2, sees f u q = 0 := by
  have hq : (face v).1 ⊆ q.2 := by rw [h]; exact inter_subset_right
  -- count the sets `b` first, and then the sets `y` between `v₂ ∪ b` and the union
  calc ∑ u with face u = face v ∧ v.2 ⊆ u.2, sees f u q
      = ∑ y ∈ Icc (face v).1 (face v).2, if v.2 ⊆ y then sees f (y, y) q else 0 := by
        rw [← filter_filter, sum_filter]
        exact sum_face_snd (face v) fun y => if v.2 ⊆ y then sees f (y, y) q else 0
    _ = ∑ y ∈ Icc (face v).1 (face v).2, ∑ b with q.2 ⊆ b ∧ f b = .bot,
          if v.2 ∪ b ⊆ y then 1 else 0 := by
        refine sum_congr rfl fun y _ => ?_
        by_cases hy : v.2 ⊆ y
        · simp only [union_subset_iff, hy, true_and, ite_true, sum_boole, sees, filter_filter]
          congr 2
          ext b
          simp only [mem_filter, mem_Icc_iff_subset, mem_univ, true_and]
          tauto
        · simp only [union_subset_iff, hy, false_and, ite_false, sum_const_zero]
    _ = ∑ b with q.2 ⊆ b ∧ f b = .bot, if v.2 ∪ b = (face v).2 then 1 else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun b hb => ?_
        rw [sum_boole, ← natCast_card_Icc]
        congr 2
        ext y
        simp only [mem_filter, mem_Icc_iff_subset]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h =>
          ⟨⟨(hq.trans (mem_filter.1 hb).2.1).trans (subset_union_right.trans h.1), h.2⟩, h.1⟩⟩
    _ = 0 := by
        refine sum_eq_zero fun b hb => ite_eq_right fun h' => hv ?_
        obtain ⟨-, hqb, hb⟩ := mem_filter.1 hb
        refine (le_bot_iff' _).1 (hb ▸ hf fun c hc => ?_)
        by_cases hc2 : c ∈ v.2
        · exact hqb (hq (mem_inter.2 ⟨hc, hc2⟩))
        · exact (mem_union.1 (h'.superset (mem_union_left _ hc))).resolve_left hc2

/-! ### The two lists and the marks -/

/-- The pairs with values `(⊤, ⊥)`, a top set and a bottom set. -/
abbrev IsTopBot (f : Finset C → Mk 3) (q : Finset C × Finset C) : Prop :=
  f q.1 = .top ∧ f q.2 = .bot

/-- The pairs of the *short list*: a bottom set and a set of the last color. -/
abbrev IsShort (f : Finset C → Mk 3) (v : Finset C × Finset C) : Prop :=
  f v.1 = .bot ∧ f v.2 = .atom 2

/-- The pairs with two colors in increasing order. -/
abbrev IsColorPair (f : Finset C → Mk 3) (v : Finset C × Finset C) : Prop :=
  ∃ i j, i < j ∧ f v.1 = .atom i ∧ f v.2 = .atom j

/-- The short column of `q`: which pairs of the short list of its face see `q`. -/
def shortColumn (f : Finset C → Mk 3) (q v : Finset C × Finset C) : ZMod 2 :=
  if face v = face q ∧ IsShort f v then sees f v q else 0

/-- The long column of `q`: which pairs of the long list of its face see `q`. The long list consists
of the short list and of the pairs with two colors in increasing order. -/
def longColumn (f : Finset C → Mk 3) (q v : Finset C × Finset C) : ZMod 2 :=
  if face v = face q ∧ (IsShort f v ∨ IsColorPair f v) then sees f v q else 0

/-- The pairs with values `(⊤, ⊥)` of the face `Φ`. -/
def topBotPairs (f : Finset C → Mk 3) (Φ : Finset C × Finset C) :
    Set (Finset C × Finset C) :=
  {q | face q = Φ ∧ IsTopBot f q}

variable {κ : Type*} [LinearOrder κ] (key : Finset C × Finset C → κ)

/-- A pair with values `(⊤, ⊥)` is **red** if its short column is not a sum of short columns of
earlier pairs of its face, in the order of `key`. -/
def IsRed (f : Finset C → Mk 3) (q : Finset C × Finset C) : Prop :=
  IsTopBot f q ∧ shortColumn f q ∉
    span (ZMod 2) (shortColumn f '' {q' ∈ topBotPairs f (face q) | key q' < key q})

/-- A pair with values `(⊤, ⊥)` is **green** if its long column is a sum of long columns of earlier
pairs of its face, in the order of `key`. -/
def IsGreen (f : Finset C → Mk 3) (q : Finset C × Finset C) : Prop :=
  IsTopBot f q ∧ longColumn f q ∈
    span (ZMod 2) (longColumn f '' {q' ∈ topBotPairs f (face q) | key q' < key q})

/-- A pair with values `(⊤, ⊥)` is **spent** if it is neither red nor green. -/
def IsSpent (f : Finset C → Mk 3) (q : Finset C × Finset C) : Prop :=
  IsTopBot f q ∧ ¬IsRed key f q ∧ ¬IsGreen key f q

variable {key}

/-- **No pair is red and green**: a relation between long columns is a relation between short
ones. -/
theorem IsRed.not_isGreen {q : Finset C × Finset C} (h : IsRed key f q) : ¬IsGreen key f q := by
  intro h'
  -- forget the pairs with two colors
  let P : (Finset C × Finset C → ZMod 2) →ₗ[ZMod 2] Finset C × Finset C → ZMod 2 :=
    LinearMap.pi fun v => if IsShort f v then LinearMap.proj v else 0
  have hP : ∀ q, P (longColumn f q) = shortColumn f q := fun q => funext fun v => by
    simp only [P, LinearMap.pi_apply, shortColumn]
    by_cases hv : IsShort f v
    · rw [ite_eq_left hv, LinearMap.proj_apply, longColumn]
      exact if_congr (by tauto) rfl rfl
    · rw [ite_eq_right hv, ite_eq_right fun h => hv h.2, LinearMap.zero_apply]
  have := mem_map_of_mem (f := P) h'.2
  rw [map_span, hP, ← Set.image_comp] at this
  exact h.2 (by simpa only [Function.comp_def, hP] using this)

/-- The red and the spent pairs are the pairs with values `(⊤, ⊥)` that are not green. -/
theorem isRed_or_isSpent_iff {q : Finset C × Finset C} :
    IsRed key f q ∨ IsSpent key f q ↔ IsTopBot f q ∧ ¬IsGreen key f q := by
  refine ⟨?_, fun h => or_iff_not_imp_left.2 fun h' => ⟨h.1, h', h.2⟩⟩
  rintro (h | h)
  exacts [⟨h.1, h.not_isGreen⟩, ⟨h.1, h.2.2⟩]

/-! ### How many pairs are marked -/

/-- The red pairs of a face are kept when one goes through the short columns. -/
theorem setOf_isRed_eq (Φ : Finset C × Finset C) :
    {q | face q = Φ ∧ IsRed key f q} =
      greedyKept (ZMod 2) key (shortColumn f) (topBotPairs f Φ) := by
  ext q
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨⟨rfl, h.1⟩, h.2⟩
  · rintro ⟨⟨rfl, h⟩, h'⟩
    exact ⟨rfl, h, h'⟩

/-- The red and the spent pairs of a face are kept when one goes through the long columns. -/
theorem setOf_isRed_or_isSpent_eq (Φ : Finset C × Finset C) :
    {q | face q = Φ ∧ (IsRed key f q ∨ IsSpent key f q)} =
      greedyKept (ZMod 2) key (longColumn f) (topBotPairs f Φ) := by
  ext q
  simp only [isRed_or_isSpent_iff]
  constructor
  · rintro ⟨rfl, h, h'⟩
    exact ⟨⟨rfl, h⟩, fun h'' => h' ⟨h, h''⟩⟩
  · rintro ⟨⟨rfl, h⟩, h'⟩
    exact ⟨rfl, h, fun h'' => h' h''.2⟩

variable [Finite C]

/-- **(a)** The short columns of the red pairs of a face are linearly independent. -/
theorem linearIndepOn_shortColumn_isRed (hkey : Function.Injective key)
    (Φ : Finset C × Finset C) :
    LinearIndepOn (ZMod 2) (shortColumn f) {q | face q = Φ ∧ IsRed key f q} :=
  setOf_isRed_eq (key := key) Φ ▸ linearIndepOn_greedyKept hkey

/-- **(b)** The long columns of the red and the spent pairs of a face are linearly independent. -/
theorem linearIndepOn_longColumn_isRed_or_isSpent (hkey : Function.Injective key)
    (Φ : Finset C × Finset C) :
    LinearIndepOn (ZMod 2) (longColumn f)
      {q | face q = Φ ∧ (IsRed key f q ∨ IsSpent key f q)} :=
  setOf_isRed_or_isSpent_eq (key := key) Φ ▸ linearIndepOn_greedyKept hkey

/-- **(b)** The long column of every pair with values `(⊤, ⊥)`, in particular of a green one, is a
sum of long columns of red and spent pairs of its face. -/
theorem longColumn_mem_span (key : Finset C × Finset C → κ) {q : Finset C × Finset C}
    (h : IsTopBot f q) : longColumn f q ∈ span (ZMod 2)
      (longColumn f '' {q' | face q' = face q ∧ (IsRed key f q' ∨ IsSpent key f q')}) := by
  rw [setOf_isRed_or_isSpent_eq]
  exact span_mono (Set.image_mono Set.inter_subset_left)
    (mem_span_greedyKept (K := ZMod 2) (key := key) (s := topBotPairs f (face q)) ⟨rfl, h⟩)

omit [Finite C] in
open scoped Classical in
/-- **(c) How many pairs are marked**: on every face the pairs with values `(⊤, ⊥)` are at most as
many as the red pairs, the green pairs and the pairs with two colors in increasing order
together. -/
theorem card_topBot_le [Fintype C] (hkey : Function.Injective key) (Φ : Finset C × Finset C) :
    #{q | face q = Φ ∧ IsTopBot f q} ≤ #{q | face q = Φ ∧ IsRed key f q} +
      #{q | face q = Φ ∧ IsGreen key f q} + #{q | face q = Φ ∧ IsColorPair f q} := by
  set red : Finset (Finset C × Finset C) := {q | face q = Φ ∧ IsRed key f q} with hred
  set col : Finset (Finset C × Finset C) := {q | face q = Φ ∧ IsColorPair f q} with hcol
  set kept : Finset (Finset C × Finset C) :=
    {q | face q = Φ ∧ (IsRed key f q ∨ IsSpent key f q)} with hkept
  -- the long columns lie in the span of the short columns of the red pairs and of the unit vectors
  -- of the pairs with two colors
  let T : Finset (Finset C × Finset C → ZMod 2) :=
    red.image (shortColumn f) ∪ col.image fun v => Pi.single v 1
  have hT : ∀ q, face q = Φ → IsTopBot f q →
      longColumn f q ∈ span (ZMod 2) (T : Set (Finset C × Finset C → ZMod 2)) := fun q hΦ hq => by
    have h : longColumn f q = shortColumn f q + ∑ v ∈ col, sees f v q • Pi.single v 1 := by
      funext v
      rw [Pi.add_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hv : v ∈ col ↔ face v = Φ ∧ IsColorPair f v := by simp [hcol]
      have hne : IsShort f v → ¬IsColorPair f v := by
        rintro ⟨h, -⟩ ⟨i, _, -, h', -⟩
        exact absurd (h.symm.trans h') (by simp)
      rw [sum_ite_eq, longColumn, shortColumn, hΦ]
      simp only [hv]
      by_cases h1 : face v = Φ <;> by_cases h2 : IsShort f v <;> by_cases h3 : IsColorPair f v <;>
        simp only [h1, h2, h3, true_and, false_and, or_true, or_false, ite_true, ite_false,
          add_zero, zero_add]
      exact absurd h3 (hne h2)
    rw [h]
    refine add_mem ?_ (sum_mem fun v hv => smul_mem _ _ (subset_span ?_))
    · have := mem_span_greedyKept (K := ZMod 2) (key := key) (v := shortColumn f)
        (s := topBotPairs f Φ) ⟨hΦ, hq⟩
      refine span_mono ?_ this
      rintro _ ⟨q', hq', rfl⟩
      have h' : q' ∈ {q | face q = Φ ∧ IsRed key f q} := setOf_isRed_eq (key := key) Φ ▸ hq'.1
      exact mem_coe.2 (mem_union_left _ (mem_image_of_mem _ (by simpa [hred] using h')))
    · exact mem_coe.2 (mem_union_right _ (mem_image_of_mem _ hv))
  have h1 : #kept ≤ #T := by
    have hq : ∀ q, q ∈ kept ↔ face q = Φ ∧ (IsRed key f q ∨ IsSpent key f q) := by simp [hkept]
    have hli : LinearIndependent (ZMod 2) fun q : kept => longColumn f q :=
      (linearIndepOn_longColumn_isRed_or_isSpent (f := f) hkey Φ).mono fun q => (hq q).1
    simpa using linearIndependent_le_span_aux' _ hli T (by
      rintro _ ⟨q, rfl⟩
      obtain ⟨h, h'⟩ := (hq q).1 q.2
      exact hT q h (isRed_or_isSpent_iff.1 h').1)
  have h2 : #T ≤ #red + #col :=
    (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
  calc _ ≤ #(kept ∪ ({q | face q = Φ ∧ IsGreen key f q} : Finset _)) := by
        refine card_le_card fun q hq => ?_
        obtain ⟨-, hq, hq'⟩ := mem_filter.1 hq
        by_cases hg : IsGreen key f q
        · exact mem_union_right _ (by simp [hq, hg])
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hq, isRed_or_isSpent_iff.2 ⟨hq', hg⟩⟩)
    _ ≤ _ := (card_union_le _ _).trans (by omega)

end PosetLaws.M3
