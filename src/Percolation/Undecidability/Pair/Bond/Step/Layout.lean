/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.MargPoly
public import Percolation.Undecidability.Pair.Bond.PrivatePaths.Defs
public import Percolation.Undecidability.Pair.Bond.Stars.Rectangular.FullRank

/-!
# The labels for one arity reduction

A centre has one private path to each of its arms. The arm type depends on the centre;
choosing an enumeration of the disjoint sum only at the end avoids imposing an order on
the centres or the paths. See `GUIDE.md` §10, pair probabilities of bond laws.
-/

@[expose] public section

open scoped Percolation.Partitions

namespace Percolation.BondPair

/-- Stars on `A`, with an injective placement of the arms of each centre. -/
structure StarFamily (A : Type*) where
  /-- Index set of centres. -/
  Center : Type
  /-- Labels on the arms of each centre. -/
  Arm : Center → Type
  /-- Attachment of the arms to the original label set. -/
  arm : ∀ w, Arm w ↪ A

/-- Centres, two private labels per arm and two additional leaves. -/
def addPreLabels (m c : ℕ) : ℕ :=
  rectH m c * (1 + 2 * m) + rectL c * (1 + 2 * (c + 1)) + 2

/-- The two pair monitors use six more labels between them. -/
def addStepLabels (m c : ℕ) : ℕ := addPreLabels m c + 6

/-- Expanded number of additional labels. -/
theorem addStepLabels_eq (m c : ℕ) :
    addStepLabels m c = rectH m c * (1 + 2 * m) + rectL c * (1 + 2 * (c + 1)) + 8 := by
  rw [addStepLabels, addPreLabels, Nat.add_assoc]

/-- Geometry of an arity reduction, including the marginals left unchanged. -/
structure StepGeom where
  /-- Number of old labels. -/
  n : ℕ
  /-- Number in the first of the two smaller marginals. -/
  m : ℕ
  /-- Number of common labels. -/
  c : ℕ
  /-- The overlap is nonempty. -/
  hc1 : 1 ≤ c
  /-- Both new marginals are smaller. -/
  hcm : c < m
  /-- The marginal to be eliminated. -/
  fA : Fin (m + 1) ↪ Fin n
  /-- Other marginal readings. -/
  rest : MargSpec n

namespace StepGeom

variable (G : StepGeom)

/-- The first new marginal has at least two labels. -/
theorem hm : 2 ≤ G.m := G.hc1.trans_lt G.hcm

/-- Number of first-family centres. -/
abbrev h := rectH G.m G.c

/-- Number of second-family centres. -/
abbrev l := rectL G.c

/-- Number of labels before adding the monitors. -/
abbrev n₀ := G.n + addPreLabels G.m G.c

/-- Total number of labels after one step. -/
abbrev n₁ := G.n₀ + 6

/-- Number of output labels in terms of the step cost. -/
theorem n₁_eq : G.n₁ = G.n + addStepLabels G.m G.c := Nat.add_assoc _ _ _

/-- The first `c` labels of the first marginal. -/
def C : Finset (Fin G.m) := Finset.univ.map (Fin.castLEEmb G.hcm.le)

/-- The overlap has the prescribed size. -/
@[simp] theorem card_C : G.C.card = G.c := by simp [C]

/-- The overlap is nonempty. -/
theorem card_C_pos : 1 ≤ G.C.card := G.card_C.symm ▸ G.hc1

/-- The second marginal consists of the overlap and the omitted label. -/
abbrev T := Option G.C

/-- Size of the second marginal. -/
theorem card_T : Fintype.card G.T = G.c + 1 := by simp [T]

/-- Numbering of the second marginal. -/
noncomputable def idxT : G.T ≃ Fin (G.c + 1) := Fintype.equivFinOfCardEq G.card_T

/-- Identify the omitted label with `none`. -/
def embA : Option (Fin G.m) ↪ Fin G.n := (finSuccEquiv G.m).symm.toEmbedding.trans G.fA

/-- The two sorts of centres, organized as a single star family. -/
def family : StarFamily (Option (Fin G.m)) where
  Center := Fin G.h ⊕ Fin G.l
  Arm := Sum.elim (fun _ => Fin G.m) (fun _ => G.T)
  arm := Sum.rec (fun _ => ⟨some, Option.some_injective _⟩) (fun _ => ⟨embT G.C, embT_injective _⟩)

/-- Centre indices in the two families. -/
abbrev Center := Fin G.h ⊕ Fin G.l

/-- The arm alphabet of one centre. -/
abbrev Arm (w : G.Center) := G.family.Arm w

/-- The arms of each centre form a finite type. -/
instance armFintype (w : G.Center) : Fintype (G.Arm w) := by
  cases w
  · exact inferInstanceAs (Fintype (Fin G.m))
  · exact inferInstanceAs (Fintype G.T)

/-- Equality of arms is decidable in either family. -/
instance armDecidableEq (w : G.Center) : DecidableEq (G.Arm w) := by
  cases w
  · exact inferInstanceAs (DecidableEq (Fin G.m))
  · exact inferInstanceAs (DecidableEq G.T)

/-- Every centre has an incident arm. -/
instance armNonempty (w : G.Center) : Nonempty (G.Arm w) := by
  cases w
  · exact ⟨(⟨0, G.hcm.bot_lt⟩ : Fin G.m)⟩
  · exact ⟨(none : G.T)⟩

/-- Each arm set has at most `m` labels. -/
theorem card_arm_le (w : G.Center) : Fintype.card (G.Arm w) ≤ G.m := by
  cases w
  · exact (Fintype.card_fin G.m).le
  · exact G.card_T.trans_le G.hcm

/-- Placement of the arms in the original network. -/
def armEmb (w : G.Center) : G.Arm w ↪ Fin G.n := (G.family.arm w).trans G.embA

/-- A path is identified by its centre and its arm. -/
abbrev PPath := Σ w : G.Center, G.Arm w

/-- Old vertices and centres remain after suppressing the internal path vertices. -/
abbrev KStruct := Fin G.n ⊕ G.Center

/-- Structural labels, including the private path vertices. -/
abbrev Struct := G.KStruct ⊕ (G.PPath × Fin 2)

/-- Original endpoint of a path. -/
def endB (a : G.PPath) : G.KStruct := .inl (G.armEmb a.1 a.2)

/-- Centre endpoint of a path. -/
def endW (a : G.PPath) : G.KStruct := .inr a.1

/-- Path endpoints are distinct. -/
theorem endB_ne_endW (a : G.PPath) : G.endB a ≠ G.endW a := Sum.inl_ne_inr

/-- Different arms cannot represent the same unoriented path. -/
theorem endPair_injective : Function.Injective fun a => s(G.endB a, G.endW a) := by
  rintro ⟨w, i⟩ ⟨v, j⟩ he
  rcases Sym2.eq_iff.mp he with ⟨hi, hw⟩ | ⟨h, -⟩
  · have hv : w = v := Sum.inr.inj hw
    subst v
    exact congrArg (Sigma.mk w) ((G.armEmb w).injective (Sum.inl.inj hi))
  · exact (Sum.inl_ne_inr h).elim

/-- The disjoint layout has exactly the required cardinality. -/
theorem card_layout : Fintype.card (G.Struct ⊕ Fin 2) = G.n₀ := by
  have hc : Fintype.card G.PPath = G.h * G.m + G.l * (G.c + 1) := by
    rw [Fintype.card_sigma, Fintype.sum_sum_type]
    change (∑ _ : Fin G.h, Fintype.card (Fin G.m)) + (∑ _ : Fin G.l, Fintype.card G.T) = _
    simp only [Fintype.card_fin, G.card_T, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    hc, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  unfold n₀ addPreLabels h l
  ring

/-- A numbering of the labels independent of all bond probabilities. -/
noncomputable def layout : G.Struct ⊕ Fin 2 ≃ Fin G.n₀ := Fintype.equivFinOfCardEq G.card_layout

/-- Numbering of structural labels. -/
noncomputable def structEmb : G.Struct ↪ Fin G.n₀ :=
  ⟨G.layout ∘ Sum.inl, G.layout.injective.comp Sum.inl_injective⟩

/-- Numbering of kept labels. -/
noncomputable def kStructEmb : G.KStruct ↪ Fin G.n₀ :=
  ⟨G.structEmb ∘ Sum.inl, G.structEmb.injective.comp Sum.inl_injective⟩

/-- Numbering of original labels. -/
noncomputable def oldEmb : Fin G.n ↪ Fin G.n₀ :=
  ⟨G.kStructEmb ∘ Sum.inl, G.kStructEmb.injective.comp Sum.inl_injective⟩

/-- Centre label. -/
noncomputable def center (w : G.Center) : Fin G.n₀ := G.kStructEmb (.inr w)

/-- The common root of the leaves. -/
noncomputable def r₀ : Fin G.n₀ := G.oldEmb (G.fA 0)

/-- Leaf measuring the common path scale. -/
noncomputable def leafTau : Fin G.n₀ := G.layout (.inr 0)

/-- Leaf measuring the normalized test value. -/
noncomputable def leafV : Fin G.n₀ := G.layout (.inr 1)

/-- The four labels of an arm in path order. -/
noncomputable def quad (a : G.PPath) : Fin 4 → Fin G.n₀ :=
  G.structEmb ∘ quadEmb G.endB G.endW a

/-- The first smaller marginal. -/
noncomputable def first : Fin G.m ↪ Fin G.n₀ :=
  (⟨some, Option.some_injective _⟩ : Fin G.m ↪ Option (Fin G.m)).trans (G.embA.trans G.oldEmb)

/-- The second smaller marginal. -/
noncomputable def second : Fin (G.c + 1) ↪ Fin G.n₀ :=
  G.idxT.symm.toEmbedding.trans
    ((⟨embT G.C, embT_injective _⟩ : G.T ↪ Option (Fin G.m)).trans (G.embA.trans G.oldEmb))

/-- The list before the arity step. -/
def msIn : MargSpec G.n := ⟨G.m + 1, G.fA⟩ :: G.rest

/-- The smaller marginals and the transported tail. -/
noncomputable def msPre : MargSpec G.n₀ :=
  ⟨G.m, G.first⟩ :: ⟨G.c + 1, G.second⟩ :: G.rest.mapLabels G.oldEmb

/-- Keep all labels while adding two four-terminal monitors. -/
def preEmb : Fin G.n₀ ↪ Fin G.n₁ := Fin.castAddEmb 6

/-- Output list after attaching the monitors. -/
noncomputable def msOut : MargSpec G.n₁ := G.msPre.mapLabels G.preEmb

/-- The forbidden event is a diagonal block on at least one of the squares. -/
noncomputable def forbiddenEvent : Set (Setoid (Fin G.n₀)) :=
  ⋃ a : G.PPath, Setoid.comap (G.quad a) ⁻¹'
    (diagBlockEvent 1 3 0 2 ∪ diagBlockEvent 2 0 1 3)

end StepGeom

end Percolation.BondPair
