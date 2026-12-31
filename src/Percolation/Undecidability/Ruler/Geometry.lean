/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Geometry of the eighteen ports

See `GUIDE.md` §10. Each group has two chunks with three cyclic positions. Facing chunks allow
three translated matchings, indexed by comparison signs. Agreement on five tree edges propagates
to all six ports.
-/

@[expose] public section

open Finset

namespace Percolation.SiteRuler

/-- The `18` ports of the three-group ruler: `(group, chunk, position)`. -/
abbrev Port18 : Type :=
  Fin 3 × Bool × ZMod 3

/-- There are `18` ports. -/
theorem card_port18 : Fintype.card Port18 = 18 := by
  simp [ZMod.card]

/-- Concrete index `Port18 → Fin 18`: `6 * g + 3 * c + r`. -/
def port18ToFin (p : Port18) : Fin 18 :=
  ⟨6 * p.1.val + (if p.2.1 then 3 else 0) + p.2.2.val, by
    have h1 := p.1.isLt
    have h2 : p.2.2.val < 3 := p.2.2.val_lt
    split_ifs <;> omega⟩

/-- Inverse `Fin 18 → Port18`. -/
def finToPort18 (k : Fin 18) : Port18 :=
  (⟨k.val / 6, by omega⟩, decide (k.val % 6 ≥ 3), (k.val % 3 : ℕ))

/-- Equivalence `Port18 ≃ Fin 18`. -/
def port18Equiv : Port18 ≃ Fin 18 where
  toFun := port18ToFin
  invFun := finToPort18
  left_inv := by decide
  right_inv := by decide

/-- The chunk in group `g₂` facing chunk `c` in group `g₁`: like chunks for `{0, 1}` and `{1, 2}`,
opposite chunks for `{0, 2}`. -/
def facingChunk (g₁ g₂ : Fin 3) (c : Bool) : Bool :=
  if (g₁ = 0 ∧ g₂ = 2) ∨ (g₁ = 2 ∧ g₂ = 0) then !c else c

/-- Facing chunks are symmetric. -/
@[simp]
theorem facingChunk_symm (g₁ g₂ : Fin 3) (c : Bool) :
    facingChunk g₂ g₁ (facingChunk g₁ g₂ c) = c := by
  fin_cases g₁ <;> fin_cases g₂ <;> cases c <;> decide

/-- Facing chunks are injective in `c`. -/
theorem facingChunk_injective (g₁ g₂ : Fin 3) : (facingChunk g₁ g₂).Injective :=
  Function.LeftInverse.injective (facingChunk_symm g₁ g₂)

/-- **Six-cycle property**: the two chunks of the other two groups facing a single chunk do not
face each other. -/
theorem facingChunk_six_cycle {g g₁ g₂ : Fin 3} (h₁ : g ≠ g₁) (h₂ : g ≠ g₂) (h₁₂ : g₁ ≠ g₂)
    (c : Bool) : facingChunk g₁ g₂ (facingChunk g g₁ c) ≠ facingChunk g g₂ c := by
  fin_cases g <;> fin_cases g₁ <;> fin_cases g₂ <;> cases c <;> simp_all [facingChunk]

/-- Comparison sign in `ZMod 3`: `0` for `=`, `1` for `<`, `2` for `>`. -/
def rankSignZ {k : ℕ} (a b : Fin k) : ZMod 3 :=
  if a = b then 0 else if a < b then 1 else 2

/-- Equality corresponds to sign `0`. -/
@[simp]
theorem rankSignZ_self {k : ℕ} (a : Fin k) : rankSignZ a a = 0 := by
  simp [rankSignZ]

/-- Equality iff sign `0`. -/
theorem rankSignZ_eq_zero_iff {k : ℕ} {a b : Fin k} : rankSignZ a b = 0 ↔ a = b := by
  unfold rankSignZ
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1, show (2 : ZMod 3) ≠ 0 by decide]

/-- Reversing the arguments negates the comparison sign in `ZMod 3`. -/
theorem rankSignZ_comm {k : ℕ} (a b : Fin k) : rankSignZ b a = -rankSignZ a b := by
  unfold rankSignZ
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h.ne, h.ne', h, h.not_gt, show (2 : ZMod 3) = -1 by decide]
  · simp
  · simp [h.ne, h.ne', h, h.not_gt, show (1 : ZMod 3) = -2 by decide]

/-- The designated port in group `g` facing `x` at sign `u : ZMod 3` (oriented with `x` first). -/
def matePort (x : Port18) (g : Fin 3) (u : ZMod 3) : Port18 :=
  (g, facingChunk x.1 g x.2.1, x.2.2 + u)

/-- The mate lies in the prescribed group. -/
@[simp] theorem matePort_fst (x : Port18) (g : Fin 3) (u : ZMod 3) : (matePort x g u).1 = g := rfl

/-- The mate occupies the facing chunk. -/
@[simp] theorem matePort_chunk (x : Port18) (g : Fin 3) (u : ZMod 3) :
    (matePort x g u).2.1 = facingChunk x.1 g x.2.1 := rfl

/-- The mate's position is shifted by the comparison sign. -/
@[simp] theorem matePort_pos (x : Port18) (g : Fin 3) (u : ZMod 3) :
    (matePort x g u).2.2 = x.2.2 + u := rfl

/-- Designation is symmetric under reversing the sign (`-u`). -/
@[simp]
theorem matePort_matePort (x : Port18) (g : Fin 3) (u : ZMod 3) :
    matePort (matePort x g u) x.1 (-u) = x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact facingChunk_symm x.1 g x.2.1
  · simp [add_assoc]

/-- Different signs map a port to different facing ports. -/
theorem matePort_injective (x : Port18) (g : Fin 3) : (matePort x g).Injective := by
  intro u v h
  have := congrArg (fun p : Port18 => p.2.2) h
  simpa [matePort] using this

/-- Two ports in distinct groups face each other iff their chunks face each other. -/
def Facing (x y : Port18) : Prop :=
  x.1 ≠ y.1 ∧ facingChunk x.1 y.1 x.2.1 = y.2.1

/-- Facing is decidable by comparing group and chunk coordinates. -/
instance (x y : Port18) : Decidable (Facing x y) := by
  unfold Facing; infer_instance

/-- `Facing` is symmetric. -/
theorem Facing.symm {x y : Port18} (h : Facing x y) : Facing y x :=
  ⟨h.1.symm, by rw [← h.2, facingChunk_symm]⟩

/-- Two ports in distinct groups face each other iff `y = matePort x y.1 (y.2.2 - x.2.2)`. -/
theorem facing_iff_exists_matePort {x y : Port18} (hne : x.1 ≠ y.1) :
    Facing x y ↔ ∃ u : ZMod 3, y = matePort x y.1 u := by
  constructor
  · intro h
    refine ⟨y.2.2 - x.2.2, Prod.ext rfl (Prod.ext h.2.symm ?_)⟩
    simp [matePort]
  · rintro ⟨u, hu⟩
    exact ⟨hne, by rw [hu]; rfl⟩

/-- The two opponent groups of `g`, listed in strictly increasing order. -/
def opponents (g : Fin 3) : Fin 3 × Fin 3 :=
  match g with
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

/-- The opponents are distinct from the centre and listed in increasing order. -/
theorem opponents_spec (g : Fin 3) :
    (opponents g).1 < (opponents g).2 ∧ g ≠ (opponents g).1 ∧ g ≠ (opponents g).2 := by
  fin_cases g <;> decide

/-- The six ports of group `g`. -/
def groupPorts (g : Fin 3) : Finset Port18 :=
  univ.filter fun x => x.1 = g

/-- Group membership is recognized by the first coordinate. -/
@[simp]
theorem mem_groupPorts {g : Fin 3} {x : Port18} : x ∈ groupPorts g ↔ x.1 = g := by
  simp [groupPorts]

/-- Every group has `6` ports. -/
theorem card_groupPorts (g : Fin 3) : (groupPorts g).card = 6 := by
  fin_cases g <;> decide

/-- The three ports of chunk `c` in group `g`. -/
def chunkPorts (g : Fin 3) (c : Bool) : Finset Port18 :=
  univ.filter fun x => x.1 = g ∧ x.2.1 = c

/-- The first two coordinates determine chunk membership. -/
@[simp]
theorem mem_chunkPorts {g : Fin 3} {c : Bool} {x : Port18} :
    x ∈ chunkPorts g c ↔ x.1 = g ∧ x.2.1 = c := by
  simp [chunkPorts]

/-- Every chunk has `3` ports. -/
theorem card_chunkPorts (g : Fin 3) (c : Bool) : (chunkPorts g c).card = 3 := by
  fin_cases g <;> cases c <;> decide

/-- The five explicit edges of a spanning tree of `K_{3, 3}` between chunk `false` and chunk
`true` of group `g`: `(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)`. -/
def spanningTreeEdges (g : Fin 3) : List (Port18 × Port18) :=
  [ ((g, false, 0), (g, true, 0)),
    ((g, false, 0), (g, true, 1)),
    ((g, false, 0), (g, true, 2)),
    ((g, false, 1), (g, true, 0)),
    ((g, false, 2), (g, true, 0)) ]

/-- Every edge of `spanningTreeEdges g` connects chunk `false` to chunk `true` in group `g`. -/
theorem mem_spanningTreeEdges_spec {g : Fin 3} {e : Port18 × Port18}
    (he : e ∈ spanningTreeEdges g) :
    e.1.1 = g ∧ e.1.2.1 = false ∧ e.2.1 = g ∧ e.2.2.1 = true := by
  simp only [spanningTreeEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp

/-- **Propagation along the spanning tree**: if a function `f : Port18 → α` agrees on the endpoints
of every edge in `spanningTreeEdges g`, then `f` is constant on `groupPorts g`. -/
theorem eq_of_spanningTreeEdges {α : Type*} {g : Fin 3} {f : Port18 → α}
    (hf : ∀ e ∈ spanningTreeEdges g, f e.1 = f e.2) {x y : Port18}
    (hx : x.1 = g) (hy : y.1 = g) : f x = f y := by
  have h00 : f (g, false, 0) = f (g, true, 0) :=
    hf ((g, false, 0), (g, true, 0)) (by simp [spanningTreeEdges])
  have h01 : f (g, false, 0) = f (g, true, 1) :=
    hf ((g, false, 0), (g, true, 1)) (by simp [spanningTreeEdges])
  have h02 : f (g, false, 0) = f (g, true, 2) :=
    hf ((g, false, 0), (g, true, 2)) (by simp [spanningTreeEdges])
  have h10 : f (g, false, 1) = f (g, true, 0) :=
    hf ((g, false, 1), (g, true, 0)) (by simp [spanningTreeEdges])
  have h20 : f (g, false, 2) = f (g, true, 0) :=
    hf ((g, false, 2), (g, true, 0)) (by simp [spanningTreeEdges])
  have hbase : ∀ z : Port18, z.1 = g → f z = f (g, true, 0) := fun ⟨gz, cz, rz⟩ hzg => by
    subst hzg
    cases cz <;> fin_cases rz
    · exact h00
    · exact h10
    · exact h20
    · rfl
    · exact h01.symm.trans h00
    · exact h02.symm.trans h00
  exact (hbase x hx).trans (hbase y hy).symm

/-- The `54` unordered pairs of ports in distinct groups with nonfacing chunks (represented as
ordered pairs `x, y` with `x.1 < y.1`). -/
def nonfacingPairs : Finset (Port18 × Port18) :=
  univ.filter fun e => e.1.1 < e.2.1 ∧ facingChunk e.1.1 e.2.1 e.1.2.1 ≠ e.2.2.1

/-- There are `54` nonfacing external port pairs. -/
theorem card_nonfacingPairs : nonfacingPairs.card = 54 := by
  decide

/-- The `60` ordered triples `(u, v, w)` of distinct ports within a single group
(`port18Equiv u < port18Equiv v < port18Equiv w`). -/
def groupTriples : Finset (Port18 × Port18 × Port18) :=
  univ.filter fun t =>
    t.1.1 = t.2.1.1 ∧ t.1.1 = t.2.2.1 ∧
      port18Equiv t.1 < port18Equiv t.2.1 ∧ port18Equiv t.2.1 < port18Equiv t.2.2

/-- There are `60` internal triples across the three groups. -/
theorem card_groupTriples : groupTriples.card = 60 := by
  have hdisj : groupTriples =
      (univ : Finset (Fin 3)).biUnion fun g =>
        ((groupPorts g ×ˢ groupPorts g ×ˢ groupPorts g).filter fun t =>
          port18Equiv t.1 < port18Equiv t.2.1 ∧ port18Equiv t.2.1 < port18Equiv t.2.2) := by
    ext ⟨u, v, w⟩
    simp only [groupTriples, mem_filter, mem_univ, true_and, mem_biUnion, mem_product,
      mem_groupPorts]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨u.1, ⟨rfl, h1.symm, h2.symm⟩, h3, h4⟩
    · rintro ⟨g, ⟨rfl, h1, h2⟩, h3, h4⟩
      exact ⟨h1.symm, h2.symm, h3, h4⟩
  rw [hdisj, card_biUnion]
  · have hone (g : Fin 3) :
        ((groupPorts g ×ˢ groupPorts g ×ˢ groupPorts g).filter fun t =>
          port18Equiv t.1 < port18Equiv t.2.1 ∧
            port18Equiv t.2.1 < port18Equiv t.2.2).card = 20 := by
      fin_cases g <;> decide
    simp [hone]
  · intro g₁ _ g₂ _ hne
    refine Finset.disjoint_left.2 fun t h1 h2 => hne ?_
    have hg1 : t.1.1 = g₁ := (mem_groupPorts.1 (mem_product.1 (mem_filter.1 h1).1).1)
    have hg2 : t.1.1 = g₂ := (mem_groupPorts.1 (mem_product.1 (mem_filter.1 h2).1).1)
    exact hg1.symm.trans hg2

/-- Two-name comparison weight `π_u(s)`: `s` for `u = 0` (`=`), `(1 - s) / 2` for `u ≠ 0`. -/
noncomputable def pairWeightZ (s : ℝ) (u : ZMod 3) : ℝ :=
  if u = 0 then s else (1 - s) / 2

/-- The three two-name comparison weights sum to `1`. -/
theorem sum_pairWeightZ (s : ℝ) : ∑ u : ZMod 3, pairWeightZ s u = 1 := by
  have h : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [pairWeightZ, ↓reduceIte, show (1 : ZMod 3) ≠ 0 by decide,
    show (2 : ZMod 3) ≠ 0 by decide]
  ring

end Percolation.SiteRuler
