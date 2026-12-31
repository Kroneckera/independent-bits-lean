/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.OpenWeight
public import PosetLaws.Mk.Dual
public import Mathlib.Order.Minimal

/-!
# Disjoint joins and disjoint meets

Let `A₁, …, A_k` be increasing events that read pairwise disjoint blocks of bits. The map into the
star that is `⊥` where no event occurs, the color `i` where only `A i` occurs, and `⊤` where at
least two events occur is a *disjoint join* (`IsDisjointJoin`). A *disjoint meet* (`IsDisjointMeet`)
is a disjoint join with both orders turned round (`dualCubeMap`). `presentColors f` is the set of
the colors that `f` takes.

A *minterm* (`IsMinterm`) is a minimal set of ones for which the map is not at the bottom. The
criterion `isDisjointJoin_of_disjoint_minterms`: if every set of ones at the top contains two sets
of different colors, and minterms of different colors are disjoint, then the map is a disjoint join.

See `GUIDE.md` §3.9–§3.12.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws

variable {k : ℕ} {ι : Type*}

/-! ### The dual map -/

/-- The map with both orders turned round: heads and tails are exchanged, and the duality of the
star exchanges the poles and keeps the colors. -/
def dualCubeMap (f : (ι → Bool) → Mk k) (x : ι → Bool) : Mk k :=
  OrderDual.ofDual (dualIso k (f fun e => !x e))

/-- Turning both orders round keeps a map increasing. -/
theorem monotone_dualCubeMap {f : (ι → Bool) → Mk k} (hf : Monotone f) :
    Monotone (dualCubeMap f) :=
  monotone_orderIso_dual_comp_not (dualIso k) hf

/-- Turning both orders round twice changes nothing. -/
@[simp] theorem dualCubeMap_dualCubeMap (f : (ι → Bool) → Mk k) :
    dualCubeMap (dualCubeMap f) = f := by
  funext x
  simp only [dualCubeMap, Bool.not_not]
  cases f x <;> rfl

/-- The dual map is at the bottom where the map is at the top. -/
theorem dualCubeMap_eq_bot_iff (f : (ι → Bool) → Mk k) (x : ι → Bool) :
    dualCubeMap f x = .bot ↔ f (fun e => !x e) = .top := by
  cases h : f (fun e => !x e) <;> simp [dualCubeMap, h]

/-- The dual map is at the top where the map is at the bottom. -/
theorem dualCubeMap_eq_top_iff (f : (ι → Bool) → Mk k) (x : ι → Bool) :
    dualCubeMap f x = .top ↔ f (fun e => !x e) = .bot := by
  cases h : f (fun e => !x e) <;> simp [dualCubeMap, h]

/-- The dual map keeps the colors. -/
theorem dualCubeMap_eq_atom_iff (f : (ι → Bool) → Mk k) (x : ι → Bool) (i : Fin k) :
    dualCubeMap f x = .atom i ↔ f (fun e => !x e) = .atom i := by
  cases h : f (fun e => !x e) <;> simp [dualCubeMap, h]

/-! ### Joins, meets and the colors of a map -/

/-- A map `f` is a **disjoint join** if there are increasing events `A i` that read pairwise
disjoint blocks `B i` of coordinates, such that `f` is `⊥` where no event occurs, the color `i`
where only `A i` occurs, and `⊤` where at least two events occur. -/
def IsDisjointJoin (f : (ι → Bool) → Mk k) : Prop :=
  ∃ (B : Fin k → Finset ι) (A : Fin k → Set (ι → Bool)), Pairwise (Function.onFun Disjoint B) ∧
    (∀ i, IsUpperSet (A i) ∧ DependsOn (· ∈ A i) (B i : Set ι)) ∧
      ∀ x, (f x = .bot ↔ ∀ i, x ∉ A i) ∧ ∀ i, f x = .atom i ↔ x ∈ A i ∧ ∀ j ≠ i, x ∉ A j

/-- A map is a **disjoint meet** if it is a disjoint join with both orders turned round. -/
def IsDisjointMeet (f : (ι → Bool) → Mk k) : Prop :=
  IsDisjointJoin (dualCubeMap f)

/-- The dual of a map is a disjoint meet if the map is a disjoint join. -/
theorem isDisjointMeet_dualCubeMap_iff (f : (ι → Bool) → Mk k) :
    IsDisjointMeet (dualCubeMap f) ↔ IsDisjointJoin f := by
  rw [IsDisjointMeet, dualCubeMap_dualCubeMap]

open Classical in
/-- The colors that a map takes. -/
noncomputable def presentColors (f : (ι → Bool) → Mk k) : Finset (Fin k) :=
  {i | ∃ x, f x = .atom i}

/-- Membership in the colors that a map takes. -/
@[simp] theorem mem_presentColors {f : (ι → Bool) → Mk k} {i : Fin k} :
    i ∈ presentColors f ↔ ∃ x, f x = .atom i := by
  simp [presentColors]

/-- A map and its dual take the same colors. -/
@[simp] theorem presentColors_dualCubeMap (f : (ι → Bool) → Mk k) :
    presentColors (dualCubeMap f) = presentColors f := by
  ext i
  simp only [mem_presentColors, dualCubeMap_eq_atom_iff]
  exact ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨x, hx⟩ => ⟨fun e => !x e, by simpa using hx⟩⟩

/-- Under full support the colors taken are the colors of positive mass. -/
theorem presentColors_eq_support_readingLaw [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : FullSupport p) (f : (ι → Bool) → Mk k) :
    presentColors f = ({i | readingLaw p f (.atom i) ≠ 0} : Finset (Fin k)) := by
  ext i
  simp [readingLaw_eq_zero_iff hp]

/-- The colors of nonzero mass are taken, for all real biases. -/
theorem support_readingLaw_subset_presentColors [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (f : (ι → Bool) → Mk k) :
    ({i | readingLaw p f (.atom i) ≠ 0} : Finset (Fin k)) ⊆ presentColors f := fun i hi => by
  by_contra h
  exact (mem_filter.1 hi).2 ((bernExp_congr p fun x =>
    ite_eq_right fun hx => h (mem_presentColors.2 ⟨x, hx⟩)).trans (bernExp_const p 0))

/-- An increasing map that never takes the value `⊤` takes at most one color. -/
theorem card_presentColors_le_one_of_ne_top {f : (ι → Bool) → Mk k} (hf : Monotone f)
    (h : f ⊤ ≠ .top) : #(presentColors f) ≤ 1 := by
  refine card_le_one.2 fun i hi j hj => ?_
  obtain ⟨x, hx⟩ := mem_presentColors.1 hi
  obtain ⟨y, hy⟩ := mem_presentColors.1 hj
  have h1 := ((atom_le_iff i _).1 (hx ▸ hf (le_top (a := x)))).resolve_right h
  have h2 := ((atom_le_iff j _).1 (hy ▸ hf (le_top (a := y)))).resolve_right h
  exact Mk.atom.inj (h1.symm.trans h2)

/-! ### Minterms -/

variable [DecidableEq ι] {f : (ι → Bool) → Mk k} {X Y S : Finset ι} {i j : Fin k}

/-- A **minterm**: a minimal set of ones for which the map is not at the bottom. -/
def IsMinterm (f : (ι → Bool) → Mk k) (X : Finset ι) : Prop :=
  Minimal (fun S => f (onesPoint S) ≠ .bot) X

/-- Below a minterm the map is at the bottom. -/
theorem IsMinterm.eq_bot (hX : IsMinterm f X) (h : Y ⊂ X) : f (onesPoint Y) = .bot :=
  not_not.1 (hX.not_prop_of_lt h)

/-- Every set of ones for which the map is not at the bottom contains a minterm. -/
theorem exists_isMinterm_subset (hS : f (onesPoint S) ≠ .bot) :
    ∃ X ⊆ S, IsMinterm f X :=
  exists_minimal_le_of_wellFoundedLT _ S hS

/-- A set of ones of the color `i` contains a minterm of the color `i`. -/
theorem exists_isMinterm_subset_of_eq_atom (hf : Monotone f)
    (hS : f (onesPoint S) = .atom i) :
    ∃ X ⊆ S, IsMinterm f X ∧ f (onesPoint X) = .atom i := by
  obtain ⟨X, hXS, hX⟩ := exists_isMinterm_subset (f := f) (S := S) (by simp [hS])
  exact ⟨X, hXS, hX, ((le_atom_iff _ i).1 (hS ▸ hf (monotone_onesPoint hXS))).resolve_left hX.prop⟩

/-- A set of ones that contains two sets of different colors is at the top. -/
theorem eq_top_of_atom_of_atom (hf : Monotone f) (hX : f (onesPoint X) = .atom i)
    (hY : f (onesPoint Y) = .atom j) (hij : i ≠ j) (hXS : X ⊆ S) (hYS : Y ⊆ S) :
    f (onesPoint S) = .top :=
  eq_top_of_le_of_atom_le (hX ▸ hf (monotone_onesPoint hXS)) (hY ▸ hf (monotone_onesPoint hYS))
    (by simp) (by simpa using hij)

/-- The increasing event that a minterm of the color `i` occurs. -/
def mintermEvent (f : (ι → Bool) → Mk k) (i : Fin k) : Set (ι → Bool) :=
  {x | ∃ X, IsMinterm f X ∧ f (onesPoint X) = .atom i ∧ onesPoint X ≤ x}

/-- If the color `i` occurs below the word `x`, then a minterm of the color `i` occurs in `x`. -/
theorem mem_mintermEvent (hf : Monotone f) {x : ι → Bool}
    (hS : f (onesPoint S) = .atom i) (hx : onesPoint S ≤ x) : x ∈ mintermEvent f i := by
  obtain ⟨X, hXS, hX, hXi⟩ := exists_isMinterm_subset_of_eq_atom hf hS
  exact ⟨X, hX, hXi, (monotone_onesPoint hXS).trans hx⟩

/-- Where a minterm of the color `i` occurs, the map is at least the color `i`. -/
theorem atom_le_of_mem_mintermEvent (hf : Monotone f) {x : ι → Bool}
    (hx : x ∈ mintermEvent f i) : .atom i ≤ f x := by
  obtain ⟨X, -, hXi, hXx⟩ := hx
  exact hXi ▸ hf hXx

open Classical in
/-- The event of the minterms of a color reads the coordinates of these minterms. -/
theorem dependsOn_mintermEvent [Fintype ι] (f : (ι → Bool) → Mk k) (i : Fin k) :
    DependsOn (· ∈ mintermEvent f i)
      (({a | ∃ X, IsMinterm f X ∧ f (onesPoint X) = .atom i ∧ a ∈ X} : Finset ι) : Set ι) := by
  have key : ∀ x y : ι → Bool,
      (∀ a ∈ (({a | ∃ X, IsMinterm f X ∧ f (onesPoint X) = .atom i ∧ a ∈ X} : Finset ι) : Set ι),
        x a = y a) → x ∈ mintermEvent f i → y ∈ mintermEvent f i := by
    rintro x y hxy ⟨X, hX, hXi, hXx⟩
    refine ⟨X, hX, hXi, fun a => Bool.le_iff_imp.2 fun ha => ?_⟩
    rw [← hxy a (mem_coe.2 (mem_filter.2 ⟨mem_univ a, X, hX, hXi, of_decide_eq_true ha⟩))]
    exact Bool.le_iff_imp.1 (hXx a) ha
  exact fun x y hxy => propext ⟨key x y hxy, key y x fun a ha => (hxy a ha).symm⟩

/-- **A criterion for disjoint joins.** If every set of ones at the top contains two sets of
different colors, and minterms of different colors are disjoint, then the map is a disjoint join:
the event `i` is the occurrence of a minterm of the color `i`. -/
theorem isDisjointJoin_of_disjoint_minterms [Finite ι] (hf : Monotone f)
    (htop : ∀ S : Finset ι, f (onesPoint S) = .top → ∃ X ⊆ S, ∃ Y ⊆ S, ∃ i j, i ≠ j ∧
      f (onesPoint X) = .atom i ∧ f (onesPoint Y) = .atom j)
    (hdisj : ∀ X Y i j, IsMinterm f X → IsMinterm f Y → f (onesPoint X) = .atom i →
      f (onesPoint Y) = .atom j → i ≠ j → Disjoint X Y) :
    IsDisjointJoin f := by
  classical
  have := Fintype.ofFinite ι
  have hones (x : ι → Bool) : onesPoint (openSetEquiv ι x) = x :=
    (openSetEquiv ι).symm_apply_apply x
  -- at the top two events occur, and off the bottom at least one
  have h2 (x : ι → Bool) (hx : f x = .top) :
      ∃ i j, i ≠ j ∧ x ∈ mintermEvent f i ∧ x ∈ mintermEvent f j := by
    obtain ⟨X, hXS, Y, hYS, i, j, hij, hXi, hYj⟩ := htop (openSetEquiv ι x) (by rwa [hones])
    exact ⟨i, j, hij, mem_mintermEvent hf hXi ((monotone_onesPoint hXS).trans (hones x).le),
      mem_mintermEvent hf hYj ((monotone_onesPoint hYS).trans (hones x).le)⟩
  refine ⟨fun i => {a | ∃ X, IsMinterm f X ∧ f (onesPoint X) = .atom i ∧ a ∈ X}, mintermEvent f,
    fun i j hij => disjoint_left.2 fun a ha hb => ?_, fun i => ⟨?_, dependsOn_mintermEvent f i⟩,
    fun x => ⟨⟨fun hx i hi => ?_, fun hx => ?_⟩, fun i => ⟨fun hx => ⟨?_, fun j hj hxj => hj ?_⟩,
      fun ⟨hi, hj⟩ => ?_⟩⟩⟩
  · obtain ⟨X, hX, hXi, haX⟩ := (mem_filter.1 ha).2
    obtain ⟨Y, hY, hYj, haY⟩ := (mem_filter.1 hb).2
    exact disjoint_left.1 (hdisj X Y i j hX hY hXi hYj hij) haX haY
  · rintro x y hxy ⟨X, hX, hXi, hXx⟩
    exact ⟨X, hX, hXi, hXx.trans hxy⟩
  · have h := atom_le_of_mem_mintermEvent hf hi
    rw [hx, le_bot_iff'] at h
    exact nomatch h
  · cases hfx : f x with
    | bot => rfl
    | atom i => exact (hx i (mem_mintermEvent hf (by rwa [hones]) (hones x).le)).elim
    | top =>
      obtain ⟨i, -, -, hi, -⟩ := h2 x hfx
      exact (hx i hi).elim
  · exact mem_mintermEvent hf (by rwa [hones]) (hones x).le
  · exact (atom_le_atom_iff j i).1 (hx ▸ atom_le_of_mem_mintermEvent hf hxj)
  · refine ((atom_le_iff i _).1 (atom_le_of_mem_mintermEvent hf hi)).resolve_right fun hx => ?_
    obtain ⟨a, b, hab, ha, hb⟩ := h2 x hx
    by_cases hai : a = i
    · exact hj b (fun hbi => hab (hai.trans hbi.symm)) hb
    · exact hj a hai ha

omit [DecidableEq ι] in
/-- An increasing map that never takes the value `⊤` is a disjoint join. -/
theorem isDisjointJoin_of_ne_top [Finite ι] (hf : Monotone f) (h : f ⊤ ≠ .top) :
    IsDisjointJoin f := by
  classical
  have hS (S : Finset ι) : f (onesPoint S) ≠ .top := fun hS =>
    h ((top_le_iff' _).1 (hS ▸ hf le_top))
  exact isDisjointJoin_of_disjoint_minterms hf (fun S h => (hS S h).elim)
    fun X Y i j _ _ hX hY hij => (hS (X ∪ Y)
      (eq_top_of_atom_of_atom hf hX hY hij subset_union_left subset_union_right)).elim

end PosetLaws.Mk
