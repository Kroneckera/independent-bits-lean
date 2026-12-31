/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Syntax.Defs
public import PosetLaws.Undecidability.Compactness.Statements
public import Percolation.FourPoint.Defs
public import Tarski.RealAlgebraicGeometry.Semialgebraic.Defs

/-!
# Computability, undecidability and definability of the law spaces: definitions

Outline: `GUIDE.md` §10.10. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`.

Instances of decision problems on laws of partitions are given as syntax: integer polynomials
`PolyList P`, integer linear forms `LinForm P` and the quadratics
`oneNegSquare (L, Z) μ = ∑ⱼ Lⱼ(μ)² - Z(μ)²` in the coordinates of a vector `μ : P → ℝ`, all from
`PosetLaws.Syntax.Defs` of `PosetLaws`. Constants are multiples of the total mass `∑ a, μ a`.

* `LinSystem P` is a system of linear equalities, weak inequalities and one strict inequality
  (`LinSystem.Feasible`).
* `Percolation.Codes` holds a `Primcodable` instance on `Setoid (Fin n)`, through a numbering of
  this finite type. `partitionCode π` is a code of `π` in `ℕ` given by one rule for every `n`, so a
  single algorithm can read partitions of every `Fin n`
  (`PosetLaws.Undecidability.RatVec.onPartitions`).
* `IsComputablyCompact K`: `K` is compact, and a computable function lists, for each accuracy
  `1 / (k + 1)` in total variation, finitely many rational vectors of `K` that approximate every
  vector of `K`.

Classes of laws, beside `bondLaws`, `rankLaws`, `hyperLaws` and `siteLaws`:

* `hubLaws T`: bond networks without an edge between two hidden vertices;
* `randomRankLaws T k N`, `randomHyperLaws T N`: networks with at most `N` random hyperedges
  (`randomEdges` of `Percolation.FourPoint.Defs`), whose probability is neither `0` nor `1`;
* `starFamilyLaw p`: the law of independent stars, the star `h` joining its hidden centre to the
  terminal `i` with probability `p h i`.

For laws of four or more terminals, `blockProb μ B` is the probability that `B` lies in one block,
`pairCov μ a b c d` the covariance of `a ∼ b` and `c ∼ d`, `groupProduct g ν` the law of
independent partitions of the colour classes of `g : T → G`, and `leakage g μ` the probability
that some block meets two colours.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open PosetLaws.Undecidability (RatVec)
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

/-! ### Instances given as syntax -/

section Syntax

variable {P : Type*}

/-- A system of linear conditions, given as syntax: equalities `L = 0` for the forms of the first
list, weak inequalities `0 ≤ L` for the forms of the second list, and the strict inequality
`0 < S` for the last form. -/
abbrev LinSystem (P : Type*) : Type _ :=
  List (LinForm P) × List (LinForm P) × LinForm P

/-- Some vector of `X` satisfies the system `s`. -/
def LinSystem.Feasible (s : LinSystem P) (X : Set (P → ℝ)) : Prop :=
  ∃ μ ∈ X, (∀ L ∈ s.1, L.eval μ = 0) ∧ (∀ L ∈ s.2.1, 0 ≤ L.eval μ) ∧ 0 < s.2.2.eval μ

/-- Unfolding of `LinSystem.Feasible`. -/
theorem LinSystem.feasible_iff (s : LinSystem P) (X : Set (P → ℝ)) :
    s.Feasible X ↔
      ∃ μ ∈ X, (∀ L ∈ s.1, L.eval μ = 0) ∧ (∀ L ∈ s.2.1, 0 ≤ L.eval μ) ∧ 0 < s.2.2.eval μ :=
  Iff.rfl

/-- Feasibility is monotone in the set. -/
theorem LinSystem.Feasible.mono {s : LinSystem P} {X Y : Set (P → ℝ)} (h : s.Feasible X)
    (hXY : X ⊆ Y) : s.Feasible Y :=
  let ⟨μ, hμ, h⟩ := h
  ⟨μ, hXY hμ, h⟩

end Syntax

/-! ### Codes of partitions -/

namespace Codes

/-- The partitions of `Fin n` as a primitively encodable type, through a numbering of the finite
type `Setoid (Fin n)`. For every numbering, every function on this finite type is primitive
recursive (`Primrec.dom_finite`). -/
noncomputable scoped instance instPrimcodableSetoidFin (n : ℕ) : Primcodable (Setoid (Fin n)) :=
  Primcodable.ofEquiv (Fin (Fintype.card (Setoid (Fin n)))) (Fintype.equivFin _)

end Codes

open scoped Classical in
/-- The code of a partition `π` of `Fin n`: the sum of `2 ^ (n * i + j)` over the pairs `i ∼ j`.
It is the same rule for every `n`, so one algorithm can read the partitions of all `Fin n`. -/
noncomputable def partitionCode {n : ℕ} (π : Setoid (Fin n)) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if π i j then 2 ^ (n * i + j) else 0

/-- A rational vector on `ℕ`, read on the partitions of `Fin n` through `partitionCode`. -/
noncomputable def _root_.PosetLaws.Undecidability.RatVec.onPartitions (q : RatVec ℕ) (n : ℕ)
    (π : Setoid (Fin n)) : ℝ :=
  q.toFun (partitionCode π)

/-- Unfolding of `RatVec.onPartitions`. -/
theorem _root_.PosetLaws.Undecidability.RatVec.onPartitions_apply (q : RatVec ℕ) (n : ℕ)
    (π : Setoid (Fin n)) : q.onPartitions n π = q.toFun (partitionCode π) :=
  rfl

/-! ### Computably compact sets of vectors -/

/-- A set `K` of real vectors on a finite type is **computably compact**: it is compact, and a
computable function lists, for each `k`, finitely many rational vectors of `K` such that every
vector of `K` is within total variation `1 / (k + 1)` of one of them. -/
def IsComputablyCompact {P : Type*} [Fintype P] [DecidableEq P] [Primcodable P]
    (K : Set (P → ℝ)) : Prop :=
  IsCompact K ∧ ∃ net : ℕ → List (RatVec P), Computable net ∧ ∀ k,
    (∀ q ∈ net k, q.toFun ∈ K) ∧ ∀ μ ∈ K, ∃ q ∈ net k, tvDist μ q.toFun ≤ 1 / (k + 1)

/-! ### Classes of laws -/

section Classes

variable {T : Type*}

/-- The laws of bond networks on `T ⊕ Fin h` without an edge between two hidden vertices: every
edge has at most one member outside the terminals. Edges between terminals are allowed. These
are the laws of independent stars with hidden centres (`starFamilyLaw`) joined with edges between
terminals. -/
def hubLaws (T : Type*) : Set (Setoid T → ℝ) :=
  {ν | ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
    G.IsBond ∧ (∀ e, ((G.members e).filter fun v => v.isRight).card ≤ 1) ∧ IsBias p ∧
      ν = G.termLaw Sum.inl p}

/-- Membership in `hubLaws`. -/
theorem mem_hubLaws_iff {ν : Setoid T → ℝ} :
    ν ∈ hubLaws T ↔ ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
      G.IsBond ∧ (∀ e, ((G.members e).filter fun v => v.isRight).card ≤ 1) ∧ IsBias p ∧
        ν = G.termLaw Sum.inl p :=
  Iff.rfl

/-- Laws of networks without edges between hidden vertices are laws of bond networks. -/
theorem hubLaws_subset_bondLaws (T : Type*) : hubLaws T ⊆ bondLaws T :=
  fun _ ⟨h, m, G, p, hG, _, hp, hν⟩ => ⟨h, m, G, p, hG, hp, hν⟩

/-- The laws of networks with the terminals `T` whose hyperedges have at most `k` members and at
most `N` of which are random, that is, open with a probability other than `0` and `1`. -/
def randomRankLaws (T : Type*) (k N : ℕ) : Set (Setoid T → ℝ) :=
  {ν | ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
    (∀ e, (G.members e).card ≤ k) ∧ IsBias p ∧ (randomEdges p).card ≤ N ∧
      ν = G.termLaw Sum.inl p}

/-- Membership in `randomRankLaws`. -/
theorem mem_randomRankLaws_iff {k N : ℕ} {ν : Setoid T → ℝ} :
    ν ∈ randomRankLaws T k N ↔ ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
      (∀ e, (G.members e).card ≤ k) ∧ IsBias p ∧ (randomEdges p).card ≤ N ∧
        ν = G.termLaw Sum.inl p :=
  Iff.rfl

/-- Laws with few random hyperedges of at most `k` members have hyperedges of at most `k`
members. -/
theorem randomRankLaws_subset_rankLaws (T : Type*) (k N : ℕ) :
    randomRankLaws T k N ⊆ rankLaws T k :=
  fun _ ⟨h, m, G, p, hG, hp, _, hν⟩ => ⟨h, m, G, p, hG, hp, hν⟩

/-- The laws of hyperedge networks with the terminals `T` with at most `N` random hyperedges. -/
def randomHyperLaws (T : Type*) (N : ℕ) : Set (Setoid T → ℝ) :=
  {ν | ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
    IsBias p ∧ (randomEdges p).card ≤ N ∧ ν = G.termLaw Sum.inl p}

/-- Membership in `randomHyperLaws`. -/
theorem mem_randomHyperLaws_iff {N : ℕ} {ν : Setoid T → ℝ} :
    ν ∈ randomHyperLaws T N ↔ ∃ (h m : ℕ) (G : Network (T ⊕ Fin h) (Fin m)) (p : Fin m → ℝ),
      IsBias p ∧ (randomEdges p).card ≤ N ∧ ν = G.termLaw Sum.inl p :=
  Iff.rfl

/-- Laws with few random hyperedges are laws of hyperedge networks. -/
theorem randomHyperLaws_subset_hyperLaws (T : Type*) (N : ℕ) :
    randomHyperLaws T N ⊆ hyperLaws T :=
  fun _ ⟨h, m, G, p, hp, _, hν⟩ => ⟨h, m, G, p, hp, hν⟩

/-- Laws with few random hyperedges of at most `k` members are laws with few random
hyperedges. -/
theorem randomRankLaws_subset_randomHyperLaws (T : Type*) (k N : ℕ) :
    randomRankLaws T k N ⊆ randomHyperLaws T N :=
  fun _ ⟨h, m, G, p, _, hp, hN, hν⟩ => ⟨h, m, G, p, hp, hN, hν⟩

/-- Allowing more random hyperedges gives more laws. -/
theorem randomRankLaws_mono (T : Type*) (k : ℕ) : Monotone (randomRankLaws T k) :=
  fun _ _ hNN' _ ⟨h, m, G, p, hG, hp, hN, hν⟩ => ⟨h, m, G, p, hG, hp, hN.trans hNN', hν⟩

/-- Allowing more random hyperedges gives more laws. -/
theorem randomHyperLaws_mono (T : Type*) : Monotone (randomHyperLaws T) :=
  fun _ _ hNN' _ ⟨h, m, G, p, hp, hN, hν⟩ => ⟨h, m, G, p, hp, hN.trans hNN', hν⟩

/-- The laws with at most `N` random hyperedges of at most `k` members form a nonempty set: it
contains the law of the network without hyperedges. -/
theorem randomRankLaws_nonempty (T : Type*) (k N : ℕ) : (randomRankLaws T k N).Nonempty :=
  ⟨_, 0, 0, ⟨fun _ => ∅⟩, fun _ => 0, fun e => e.elim0, fun e => e.elim0,
    (randomEdges _).card_le_univ.trans (by simp), rfl⟩

/-- The laws with at most `N` random hyperedges form a nonempty set: it contains the law of the
network without hyperedges. -/
theorem randomHyperLaws_nonempty (T : Type*) (N : ℕ) : (randomHyperLaws T N).Nonempty :=
  (randomRankLaws_nonempty T 0 N).mono (randomRankLaws_subset_randomHyperLaws T 0 N)

/-- Independent stars: the terminals `T`, the hidden centres `H`, and for every `h : H` and every
terminal `i` an edge `(h, i)` between `i` and `h`. -/
def Network.starFamily (T H : Type*) [DecidableEq T] [DecidableEq H] :
    Network (T ⊕ H) (H × T) where
  members e := {Sum.inl e.2, Sum.inr e.1}

/-- The members of an arm of a star. -/
@[simp]
theorem Network.starFamily_members (T H : Type*) [DecidableEq T] [DecidableEq H] (e : H × T) :
    (Network.starFamily T H).members e = {Sum.inl e.2, Sum.inr e.1} :=
  rfl

/-- The law of independent stars: the star `h` joins its hidden centre to the terminal `i` by an
edge that is open with probability `p h i`. -/
noncomputable def starFamilyLaw {H : Type*} [DecidableEq T] [Fintype T] [Fintype H]
    [DecidableEq H] (p : H → T → ℝ) : Setoid T → ℝ :=
  (Network.starFamily T H).termLaw Sum.inl fun e => p e.1 e.2

/-- Unfolding of `starFamilyLaw`. -/
theorem starFamilyLaw_def {H : Type*} [DecidableEq T] [Fintype T] [Fintype H] [DecidableEq H]
    (p : H → T → ℝ) :
    starFamilyLaw p = (Network.starFamily T H).termLaw Sum.inl fun e => p e.1 e.2 :=
  rfl

end Classes

/-! ### Quantities of laws on several terminals -/

section Quantities

variable {T : Type*} [Finite T]

/-- The probability that all terminals of `B` lie in one block. -/
noncomputable def blockProb (μ : Setoid T → ℝ) (B : Finset T) : ℝ :=
  lawProb μ {π | ∀ i ∈ B, ∀ j ∈ B, π i j}

/-- Unfolding of `blockProb`. -/
theorem blockProb_def (μ : Setoid T → ℝ) (B : Finset T) :
    blockProb μ B = lawProb μ {π | ∀ i ∈ B, ∀ j ∈ B, π i j} :=
  rfl

/-- The block probability of a pair is the connection probability. -/
theorem blockProb_pair [DecidableEq T] (μ : Setoid T → ℝ) (i j : T) :
    blockProb μ {i, j} = connProb μ i j := by
  rw [blockProb_def, connProb_def]
  congr 1
  ext π
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    Set.mem_ofPred_eq]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨π.refl' i, h⟩, π.symm' h, π.refl' j⟩⟩

/-- The covariance of the events `a ∼ b` and `c ∼ d`. -/
noncomputable def pairCov (μ : Setoid T → ℝ) (a b c d : T) : ℝ :=
  lawProb μ {π | π a b ∧ π c d} - connProb μ a b * connProb μ c d

/-- Unfolding of `pairCov`. -/
theorem pairCov_def (μ : Setoid T → ℝ) (a b c d : T) :
    pairCov μ a b c d = lawProb μ {π | π a b ∧ π c d} - connProb μ a b * connProb μ c d :=
  rfl

/-- The probability that some block meets two colour classes of `g`. -/
noncomputable def leakage {G : Type*} (g : T → G) (μ : Setoid T → ℝ) : ℝ :=
  lawProb μ {π | ∃ i j, π i j ∧ g i ≠ g j}

/-- Unfolding of `leakage`. -/
theorem leakage_def {G : Type*} (g : T → G) (μ : Setoid T → ℝ) :
    leakage g μ = lawProb μ {π | ∃ i j, π i j ∧ g i ≠ g j} :=
  rfl

end Quantities

open scoped Classical in
/-- The law of the partition of `T` made of independent partitions of the colour classes of `g`,
the class of `γ` with the law `ν γ`: a partition whose blocks never meet two colours has the
product of the masses of its restrictions, and every other partition has mass `0`. -/
noncomputable def groupProduct {T G : Type*} [Fintype G] (g : T → G)
    (ν : (γ : G) → Setoid {i // g i = γ} → ℝ) (π : Setoid T) : ℝ :=
  if ∀ i j, π i j → g i = g j then ∏ γ, ν γ (π.comap Subtype.val) else 0

open scoped Classical in
/-- Unfolding of `groupProduct`. -/
theorem groupProduct_apply {T G : Type*} [Fintype G] (g : T → G)
    (ν : (γ : G) → Setoid {i // g i = γ} → ℝ) (π : Setoid T) :
    groupProduct g ν π =
      if ∀ i j, π i j → g i = g j then ∏ γ, ν γ (π.comap Subtype.val) else 0 :=
  rfl

end Percolation
