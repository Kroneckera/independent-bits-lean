/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Square.Stability
public import Percolation.Network.ContractedBond
public import Percolation.Network.OffTerminals
public import Percolation.Network.SplitEdges

/-!
# Reconstructing a square from two forbidden blocks

Cut the network at the four terminals. The edges of each resulting piece can touch only
adjacent terminals: otherwise full support puts mass on a forbidden diagonal block.
Grouping the pieces by side gives four independent effective bonds. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.Network

variable {V E T : Type*} (G : Network V E) (t : T → V)

/-- A union of edge components after cutting at the terminals `t`. -/
def ClosedOff (S : Set E) : Prop :=
  ∀ v ∉ Set.range t, ∀ e, v ∈ G.members e → ∀ f, v ∈ G.members f → (e ∈ S ↔ f ∈ S)

/-- A terminal touched by the piece containing `e` after cutting at `t`. -/
def EdgeContact (e : E) (i : T) : Prop :=
  ∀ S : Set E, G.ClosedOff t S → e ∈ S → ∃ f ∈ S, t i ∈ G.members f

/-- Direct incidence suffices for contact. -/
theorem edgeContact_of_mem {e : E} {i : T} (h : t i ∈ G.members e) : G.EdgeContact t e i :=
  fun _ _ he => ⟨e, he, h⟩

/-- Incident edges away from the cut have the same contacts. -/
theorem edgeContact_congr {v : V} (hv : v ∉ Set.range t) {e f : E}
    (he : v ∈ G.members e) (hf : v ∈ G.members f) : G.EdgeContact t e = G.EdgeContact t f := by
  funext i
  exact propext ⟨fun h S hs h' => h S hs ((hs v hv e he f hf).mpr h'),
    fun h S hs h' => h S hs ((hs v hv e he f hf).mp h')⟩

variable [Fintype E] [DecidableEq E] (p : E → ℝ)

/-- The terminal law obtained by retaining exactly the edges in `S`. -/
noncomputable def edgeLaw (S : Set E) : Setoid T → ℝ :=
  open scoped Classical in (G.comp (Subtype.val : S → E)).termLaw t (p ∘ Subtype.val)

open scoped Classical in
/-- Unfold the law on an edge set to the network indexed by its subtype. -/
theorem edgeLaw_def (S : Set E) : G.edgeLaw t p S =
    (G.comp (Subtype.val : S → E)).termLaw t (p ∘ Subtype.val) := rfl

/-- Compute a restricted law by any one-to-one enumeration of the retained edges. -/
theorem edgeLaw_eq_comp {I : Type*} [Fintype I] [DecidableEq I] {S : Set E}
    (f : I → E) (hi : Function.Injective f) (hf : ∀ e, e ∈ S ↔ ∃ i, f i = e) :
    G.edgeLaw t p S = (G.comp f).termLaw t (p ∘ f) := by
  classical
  let g : I → S := fun i => ⟨f i, (hf _).mpr ⟨i, rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j h => hi (congrArg Subtype.val h), fun e => ?_⟩
    obtain ⟨i, he⟩ := (hf _).mp e.property
    exact ⟨i, Subtype.ext he⟩
  exact ((G.comp (Subtype.val : S → E)).termLaw_comp (Equiv.ofBijective g hg) t
    (p ∘ Subtype.val)).symm

/-- Retaining all edges leaves the law unchanged. -/
@[simp] theorem edgeLaw_univ : G.edgeLaw t p Set.univ = G.termLaw t p :=
  G.edgeLaw_eq_comp t p id Function.injective_id (fun e => ⟨fun _ => ⟨e, rfl⟩, fun _ => trivial⟩)

/-- Without edges, distinct terminals give the discrete partition. -/
@[simp] theorem edgeLaw_empty (ht : Function.Injective t) :
    G.edgeLaw t p ∅ = Pi.single ⊥ 1 := by
  classical
  rw [G.edgeLaw_eq_comp t p (Empty.elim : Empty → E) (fun i => nomatch i)
    (by simp)]
  have hpart (ω) : (G.comp (Empty.elim : Empty → E)).termPartition t ω = ⊥ := by
    rw [termPartition, conn_eq_bot_of_card_le_one (fun e => nomatch e)]
    exact Setoid.ext fun _ _ => ht.eq_iff
  funext π
  rw [termLaw_apply]
  by_cases h : π = ⊥
  · subst π; simp [hpart, bernProb_univ]
  · simp [hpart, h, Ne.symm h, bernProb_empty]

/-- A partition into two edge sets sharing only terminals gives a join of independent laws. -/
theorem edgeLaw_split [Finite T] {S A B : Set E}
    (hu : ∀ e, e ∈ S ↔ e ∈ A ∨ e ∈ B) (hd : ∀ e ∈ A, e ∉ B)
    (hs : ∀ v ∉ Set.range t, ∀ e ∈ A, v ∈ G.members e → ∀ f ∈ B, v ∉ G.members f) :
    G.edgeLaw t p S = lawJoin (G.edgeLaw t p A) (G.edgeLaw t p B) := by
  classical
  let U : Finset S := univ.filter fun e => e.val ∈ A
  have hm (e : S) : e ∈ U ↔ e.val ∈ A := by simp [U]
  have hn (e : S) : e ∉ U ↔ e.val ∈ B := by
    rw [hm]
    exact ⟨fun h => ((hu _).mp e.property).resolve_left h, fun h ha => hd _ ha h⟩
  rw [edgeLaw_def, termLaw_split_edges _ _ _ U (fun v hv e he hve f hf =>
    hs v hv _ ((hm e).mp he) hve _ ((hn f).mp hf))]
  congr 1
  · symm
    refine G.edgeLaw_eq_comp t p (fun i : {e : S // e ∈ U} => i.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) (fun e => ⟨fun he => ?_, ?_⟩)
    · exact ⟨⟨⟨e, (hu _).mpr (.inl he)⟩, (hm _).mpr he⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact (hm _).mp i.property
  · symm
    refine G.edgeLaw_eq_comp t p (fun i : {e : S // e ∉ U} => i.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) (fun e => ⟨fun he => ?_, ?_⟩)
    · exact ⟨⟨⟨e, (hu _).mpr (.inr he)⟩, (hn _).mpr he⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact (hn _).mp i.property

/-- The total mass of a restricted network law is one. -/
@[simp] theorem sum_edgeLaw [Finite T] (S : Set E) : ∑ π, G.edgeLaw t p S π = 1 := by
  classical
  rw [edgeLaw_def, sum_termLaw_eq_one]

/-- Taking a terminal trace commutes with restricting the edges. -/
@[simp] theorem lawComap_edgeLaw [Finite T] {U : Type*} (q : U → T) (S : Set E) :
    lawComap q (G.edgeLaw t p S) = G.edgeLaw (t ∘ q) p S := by
  classical
  rw [edgeLaw_def, edgeLaw_def, lawComap_termLaw]

/-- Discarding labels untouched by the selected edges and extending back gives the same law. -/
theorem edgeLaw_eq_lawMap [Finite T] {U : Type*} [Finite U] (ht : Function.Injective t)
    {f : U → T} (hf : Function.Injective f) {S : Set E}
    (h : ∀ x ∉ Set.range f, ∀ e ∈ S, t x ∉ G.members e) :
    G.edgeLaw t p S = lawMap f (G.edgeLaw (t ∘ f) p S) := by
  classical
  rw [edgeLaw_def, edgeLaw_def]
  exact termLaw_eq_lawMap_of_isolated _ ht hf _ (fun x hx e => h x hx _ e.property)

/-- Any part of a bond network with valid biases is still a bond network. -/
theorem edgeLaw_mem_bondLaws [Finite V] [Finite T] (hG : G.IsBond) (hp : IsBias p) (S : Set E) :
    G.edgeLaw t p S ∈ bondLaws T := by
  classical
  exact (G.comp (Subtype.val : S → E)).termLaw_mem_bondLaws (isBond_comp hG _) t
    (fun e => hp e.val)

end Percolation.Network

namespace Percolation.BondPair

variable {T : Type*} (C : ContractedBondNet T) (q : Fin 4 → T)

/-- An off-terminal component and all edges incident to it. -/
private def componentEdges (v : C.V) : Set C.E :=
  {e | ∃ w ∈ C.net.members e, offRel C.net (univ.image (C.term ∘ q)) v w}

/-- An edge incident to a vertex lies in its component. -/
private theorem mem_componentEdges {v : C.V} {e : C.E} (h : v ∈ C.net.members e) :
    e ∈ componentEdges C q v := ⟨v, h, Setoid.refl' _ v⟩

/-- A component off the square terminals is closed under incidence away from the cut. -/
private theorem closedOff_componentEdges {v : C.V} (hv : v ∉ Set.range (C.term ∘ q)) :
    C.net.ClosedOff (C.term ∘ q) (componentEdges C q v) := by
  let Q := univ.image (C.term ∘ q)
  have hout {x : C.V} (hx : x ∉ Set.range (C.term ∘ q)) : x ∉ Q := by
    rintro h; obtain ⟨i, -, rfl⟩ := mem_image.mp h; exact hx ⟨i, rfl⟩
  intro x hx e he f hf
  have step {a b : C.E} (ha : x ∈ C.net.members a) (hb : x ∈ C.net.members b)
      (h : a ∈ componentEdges C q v) : b ∈ componentEdges C q v := by
    obtain ⟨w, hw, hr⟩ := h
    exact ⟨x, hb, (offRel C.net Q).trans' hr (.rel _ _
      ⟨(not_mem_iff_of_offRel hr).mp (hout hv), hout hx, a, hw, ha⟩)⟩
  exact ⟨step he hf, step hf he⟩

private theorem no_opposite_contacts [Finite T] (hi : Function.Injective (C.term ∘ q))
    {b c i j : Fin 4} (hbi : b ≠ i) (hbj : b ≠ j) (hci : c ≠ i) (hcj : c ≠ j) (hij : i ≠ j)
    (hz : twoAnchorDiagBlock (lawComap q (C.net.termLaw C.term C.bias)) b c i j = 0)
    (e : C.E) (hi' : C.net.EdgeContact (C.term ∘ q) e i)
    (hj' : C.net.EdgeContact (C.term ∘ q) e j) : False := by
  classical
  rw [twoAnchorDiagBlock_def, lawProb_lawComap] at hz
  let t := C.term ∘ q
  let Q := univ.image t
  have hQ (k) : t k ∈ Q := mem_image_of_mem _ (mem_univ k)
  suffices ∃ ω, C.net.conn ω (t i) (t j) ∧
      ∀ k, k ≠ i → k ≠ j → ¬C.net.conn ω (t i) (t k) by
    obtain ⟨ω, h, hn⟩ := this
    exact C.not_mem_of_lawProb_eq_zero hz ω ⟨h, hn b hbi hbj, hn c hci hcj⟩
  by_cases ho : ∃ v ∈ C.net.members e, v ∉ Set.range t
  · obtain ⟨v, hv, hv'⟩ := ho
    have ht (k) (hk : C.net.EdgeContact t e k) : compTouches C.net Q v (t k) := by
      obtain ⟨f, ⟨w, hw, hr⟩, hf⟩ := hk _ (closedOff_componentEdges C q hv')
        (mem_componentEdges C q hv)
      exact ⟨w, hr, f, hw, hf⟩
    have hvQ : v ∉ Q := by
      intro h; obtain ⟨k, -, rfl⟩ := mem_image.mp h; exact hv' ⟨k, rfl⟩
    obtain ⟨ω, hc, hn⟩ := exists_config_connecting_pair_off C.net C.card_members_eq_two Q hvQ
      (hQ i) (hQ j) (ht i hi') (ht j hj')
    exact ⟨ω, hc, fun k hki hkj => hn _ (hQ k) (hi.ne hki) (hi.ne hkj)⟩
  have hs : C.net.ClosedOff t {e} := by
    intro v hv f hf g hg
    change f = e ↔ g = e
    exact iff_of_false (fun h => ho ⟨v, h ▸ hf, hv⟩) (fun h => ho ⟨v, h ▸ hg, hv⟩)
  have ht (k) (hk : C.net.EdgeContact t e k) : t k ∈ C.net.members e := by
    obtain ⟨f, hf, h⟩ := hk _ hs rfl
    exact (show f = e from hf) ▸ h
  have he := members_eq_pair_of_card_two C.card_members_eq_two (hi.ne hij) (ht i hi') (ht j hj')
  refine ⟨fun f => decide (f = e), Network.conn_of_mem_members (by simp) (ht i hi') (ht j hj'), ?_⟩
  intro k hki hkj hc
  have hk := Network.mem_of_conn (W := (C.net.members e : Set C.V))
    (fun f hf _ _ _ _ h => (show f = e from of_decide_eq_true hf) ▸ h) hc (ht i hi')
  rw [Finset.mem_coe, he, mem_insert, mem_singleton] at hk
  exact hk.elim (hi.ne hki) (hi.ne hkj)

/-- Assign a piece to the middle side if it touches both inner vertices. Otherwise prefer
its incident outer side, leaving the fourth side for pieces missing both inner vertices. -/
noncomputable def squareSide (e : C.E) : Fin 4 := by
  classical
  let H := C.net.EdgeContact (C.term ∘ q) e
  exact if H 1 then if H 2 then 1 else 0 else if H 2 then 2 else 3

/-- The colouring is constant on each piece. -/
theorem squareSide_eq {v : C.V} (hv : v ∉ Set.range (C.term ∘ q)) {e f : C.E}
    (he : v ∈ C.net.members e) (hf : v ∈ C.net.members f) :
    squareSide C q e = squareSide C q f := by
  classical
  exact congrArg (fun H : Fin 4 → Prop =>
    if H 1 then if H 2 then 1 else 0 else if H 2 then 2 else 3)
    (C.net.edgeContact_congr _ hv he hf)

/-- Contacts are confined to the two ends of the assigned side. -/
def IsSquareCut : Prop := ∀ (e : C.E) (i : Fin 4), C.net.EdgeContact (C.term ∘ q) e i →
  i = squareSide C q e ∨ i = squareSide C q e + 1

/-- The two zero blocks imply a valid square cut. -/
theorem isSquareCut_of_diagZero [Finite T] (hi : Function.Injective (C.term ∘ q))
    (h₀₂ : twoAnchorDiagBlock (lawComap q (C.net.termLaw C.term C.bias)) 1 3 0 2 = 0)
    (h₁₃ : twoAnchorDiagBlock (lawComap q (C.net.termLaw C.term C.bias)) 2 0 1 3 = 0) :
    IsSquareCut C q := by
  classical
  intro e
  have h₀ := no_opposite_contacts C q hi (by decide) (by decide) (by decide) (by decide)
    (by decide) h₀₂ e
  have h₁ := no_opposite_contacts C q hi (by decide) (by decide) (by decide) (by decide)
    (by decide) h₁₃ e
  unfold squareSide
  dsimp only
  generalize C.net.EdgeContact (C.term ∘ q) e = H at *
  by_cases h1 : H 1 <;> by_cases h2 : H 2 <;> intro i hi' <;>
    simp only [h1, h2, ↓reduceIte] <;> fin_cases i <;>
    first | decide | exact (h₀ hi' h2).elim | exact (h₁ h1 hi').elim |
      exact (h1 hi').elim | exact (h2 hi').elim

/-- The union of the edges assigned to a set of sides. -/
def sideEdges (A : Set (Fin 4)) : Set C.E := {e | squareSide C q e ∈ A}

/-- The effective bias on one side, measured with every other side removed. -/
noncomputable def sideBias (j : Fin 4) : ℝ :=
  connProb (C.net.edgeLaw (C.term ∘ q) C.bias (sideEdges C q {j})) j (j + 1)

/-- The four effective biases lie in the unit interval. -/
theorem isBias_sideBias : IsBias (sideBias C q) := fun j =>
  connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _
    (C.net.edgeLaw_mem_bondLaws (C.term ∘ q) C.bias C.isBond C.isBias (sideEdges C q {j}))) j _

/-- Disjoint groups of colours split independently on the square. -/
theorem sideEdges_split {A B D : Set (Fin 4)} (hu : ∀ k, k ∈ A ↔ k ∈ B ∨ k ∈ D)
    (hd : ∀ k ∈ B, k ∉ D) :
    C.net.edgeLaw (C.term ∘ q) C.bias (sideEdges C q A) =
      lawJoin (C.net.edgeLaw (C.term ∘ q) C.bias (sideEdges C q B))
        (C.net.edgeLaw (C.term ∘ q) C.bias (sideEdges C q D)) := by
  refine C.net.edgeLaw_split _ _ (fun e => hu _) (fun e => hd _) ?_
  intro v hv e he hve f hf hvf
  exact hd _ he ((squareSide_eq C q hv hve hvf).symm ▸
    (show squareSide C q f ∈ D from hf))

/-- The law of one colour is a single bond between consecutive square terminals. -/
theorem IsSquareCut.side_law {C : ContractedBondNet T} {q : Fin 4 → T} (h : IsSquareCut C q)
    (hi : Function.Injective (C.term ∘ q)) (j : Fin 4) :
    C.net.edgeLaw (C.term ∘ q) C.bias (sideEdges C q {j}) =
      hyperedgeLaw {j, j + 1} (sideBias C q j) := by
  classical
  refine termLaw_eq_hyperedgeLaw_pair (C.net.comp (Subtype.val : sideEdges C q {j} → C.E))
    hi (C.bias ∘ Subtype.val) j (j + 1) ?_
  intro i hij hij' e he
  have hm := h e.val i (C.net.edgeContact_of_mem _ he)
  rw [show squareSide C q e.val = j from e.property] at hm
  exact hm.elim hij hij'

/-- A valid cut gives the exact four-bond law, with no smallness assumption. -/
theorem IsSquareCut.law_eq [Finite T] {C : ContractedBondNet T} {q : Fin 4 → T}
    (h : IsSquareCut C q) (hi : Function.Injective (C.term ∘ q)) :
    lawComap q (C.net.termLaw C.term C.bias) = bondSquareLaw (sideBias C q) := by
  have h₁ := sideEdges_split C q (A := Set.univ) (B := {0, 3}) (D := {1, 2})
    (by decide) (by decide)
  have h₂ := sideEdges_split C q (A := {0, 3}) (B := {0}) (D := {3}) (by decide) (by decide)
  have h₃ := sideEdges_split C q (A := {1, 2}) (B := {1}) (D := {2}) (by decide) (by decide)
  rw [show sideEdges C q Set.univ = Set.univ from rfl, Network.edgeLaw_univ, h₂, h₃,
    h.side_law hi, h.side_law hi, h.side_law hi, h.side_law hi] at h₁
  rw [Network.lawComap_termLaw, bondSquareLaw_eq_fourEdgeJoin]
  exact h₁

/-- A bond law near a weak square, with neither diagonal block, is exactly a square.
The recovered edge probabilities differ from the reference by at most twice the reading error. -/
theorem exactSquare_reconstruction {μ : Setoid (Fin 4) → ℝ} (hμ : μ ∈ bondLaws (Fin 4))
    {r : Fin 4 → ℝ} (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 16))
    {ε : ℝ} (hε : ε ≤ 1 / 32)
    (hclose : ∀ i j : Fin 4, |connProb μ i j - connProb (bondSquareLaw r) i j| ≤ ε)
    (hF02 : twoAnchorDiagBlock μ 1 3 0 2 = 0) (hF13 : twoAnchorDiagBlock μ 2 0 1 3 = 0) :
    ∃ r' : Fin 4 → ℝ, IsBias r' ∧ (∀ i, |r' i - r i| ≤ 2 * ε) ∧ μ = bondSquareLaw r' := by
  obtain ⟨C, rfl⟩ := exists_contractedBondNet hμ
  have hi := C.term_injective fun _ _ h =>
    (connProb_le_of_close_square hr hε hclose h).trans_lt (by norm_num)
  have h := isSquareCut_of_diagZero C id hi (by rwa [lawComap_id]) (by rwa [lawComap_id])
  have heq := h.law_eq hi
  rw [lawComap_id] at heq
  rw [heq] at hclose
  exact ⟨_, isBias_sideBias C id, bias_dist_le_of_close_square hr (isBias_sideBias C id) hε hclose,
    heq⟩

end Percolation.BondPair
