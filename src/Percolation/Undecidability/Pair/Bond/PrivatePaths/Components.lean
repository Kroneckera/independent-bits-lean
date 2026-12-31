/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.PrivatePaths.Defs
public import Percolation.Undecidability.Pair.Bond.Square.Reconstruction
public import Percolation.Law.TwoPieceBounds

/-!
# Locating the other kept labels relative to a square

Each other kept label can meet only one side of the square cut. The strict comparisons
rule out the first three sides. Positive reconstructed biases then witness incidence at
both endpoints and a piece touching both internal vertices. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

section Square

variable {T : Type*} [Finite T] {C : ContractedBondNet T} {q : Fin 4 → T}

/-- Consequences of separating a label `i` from `z` by the two vertices `x,y`. -/
structure SideBounds (μ : Setoid T → ℝ) (x y i z : T) : Prop where
  /-- The two-anchor comparison across the separator. -/
  split : (1 - connProb μ x y ^ 2) * twoAnchorY μ x i z ≤
    twoAnchorY μ x i y * twoAnchorY μ x z y
  /-- The weak-side estimate in the small-reading regime. -/
  weak : connProb μ i z ≤ (connProb μ i x + connProb μ i y) / 6

/-- The two bounds for a cut in a network with injective terminals. -/
theorem sideBounds_of_separation {V E : Type*} [Finite V] [Fintype E] [DecidableEq E]
    (G : Network V E) {t : T → V} (ht : Function.Injective t) {p : E → ℝ} (hp : IsBias p)
    {x y i z : T} (hxy : x ≠ y) (hxi : x ≠ i) (hxz : x ≠ z)
    (hyi : y ≠ i) (hyz : y ≠ z) (hiz : i ≠ z) (S : Finset E)
    (hs : ∀ v, v ≠ t x → v ≠ t y → ∀ e ∈ S, v ∈ G.members e → ∀ f ∉ S, v ∉ G.members f)
    (hi : ∀ e ∉ S, t i ∉ G.members e) (hz : ∀ e ∈ S, t z ∉ G.members e)
    (h₁ : connProb (G.termLaw t p) x y ≤ 1 / 8)
    (h₂ : connProb (G.termLaw t p) x z ≤ 1 / 8)
    (h₃ : connProb (G.termLaw t p) y z ≤ 1 / 8) : SideBounds (G.termLaw t p) x y i z :=
  ⟨twoPiece_split_ineq G t hp x y i z (ht.ne hxy) (ht.ne hxi) (ht.ne hxz) (ht.ne hyi)
    (ht.ne hyz) (ht.ne hiz) S hs hi hz,
   twoPiece_weakSide_bound G t hp x y i z (ht.ne hxy) (ht.ne hxi) (ht.ne hxz) (ht.ne hyi)
    (ht.ne hyz) (ht.ne hiz) S hs hi hz h₁ h₂ h₃⟩

private theorem bounds_of_colour (ht : Function.Injective C.term) (hq : Function.Injective q)
    (hcut : IsSquareCut C q) {i : T} (hi : i ∉ Set.range q) {e : C.E}
    (he : C.term i ∈ C.net.members e)
    (hsmall : ∀ x y, x ≠ y → connProb (C.net.termLaw C.term C.bias) (q x) (q y) ≤ 1 / 8)
    (x y z : Fin 4) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hside : ∀ j, j = squareSide C q e ∨ j = squareSide C q e + 1 → j = x ∨ j = y) :
    SideBounds (C.net.termLaw C.term C.bias) (q x) (q y) i (q z) := by
  classical
  let S := univ.filter fun f => squareSide C q f = squareSide C q e
  have hmem (f) : f ∈ S ↔ squareSide C q f = squareSide C q e := by simp [S]
  have ho : C.term i ∉ Set.range (C.term ∘ q) := by
    rintro ⟨j, hj⟩; exact hi ⟨j, ht hj⟩
  have hq' (k) : q k ≠ i := fun h => hi ⟨k, h⟩
  have hend (f) (hf : f ∈ S) (k) (hk : C.term (q k) ∈ C.net.members f) : k = x ∨ k = y := by
    apply hside
    rw [← (hmem f).mp hf]
    exact hcut f k (C.net.edgeContact_of_mem _ hk)
  refine sideBounds_of_separation C.net ht C.isBias (hq.ne hxy) (hq' x) (hq.ne hxz)
    (hq' y) (hq.ne hyz) (hq' z).symm S ?_ ?_ ?_ (hsmall _ _ hxy) (hsmall _ _ hxz)
    (hsmall _ _ hyz)
  · intro v hx hy f hf hv g hg hw
    by_cases hv' : v ∈ Set.range (C.term ∘ q)
    · obtain ⟨k, rfl⟩ := hv'
      rcases hend f hf k hv with rfl | rfl
      · exact hx rfl
      · exact hy rfl
    exact hg ((hmem g).mpr ((squareSide_eq C q hv' hw hv).trans ((hmem f).mp hf)))
  · exact fun f hf h => hf ((hmem f).mpr (squareSide_eq C q ho h he))
  · exact fun f hf h => (hend f hf z h).elim hxz.symm hyz.symm

omit [Finite T] in
/-- If a side has positive effective bias then an edge of that colour meets each specified end. -/
theorem exists_side_incident (hi : Function.Injective (C.term ∘ q)) {j : Fin 4}
    (hj : 0 < sideBias C q j) {i : Fin 4} (h : i = j ∨ i = j + 1) :
    ∃ e : C.E, squareSide C q e = j ∧ C.term (q i) ∈ C.net.members e := by
  classical
  let S := sideEdges C q {j}
  let G := C.net.comp (Subtype.val : S → C.E)
  let t := C.term ∘ q
  have hne : t j ≠ t (j + 1) := hi.ne (by fin_cases j <;> decide)
  by_contra hn
  have hiso {ω} {v} (hc : G.conn ω (t i) v) : v = t i :=
    Network.mem_of_conn (W := {t i}) (fun e _ u hu h' _ _ => by
      obtain rfl : u = t i := h'
      exact (hn ⟨e.val, e.property, hu⟩).elim) hc rfl
  have hempty : {ω | G.conn ω (t j) (t (j + 1))} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω hc
    rcases h with rfl | rfl
    · exact hne (hiso hc).symm
    · exact hne (hiso ((G.conn ω).symm' hc))
  change 0 < connProb (G.termLaw t (C.bias ∘ Subtype.val)) j (j + 1) at hj
  rw [connProb_termLaw, hempty, bernProb_empty] at hj
  exact lt_irrefl _ hj

end Square

variable {K P : Type*} [Finite K] [Fintype P]
  {endB endW : P → K} {C : ContractedBondNet (K ⊕ (P × Fin 2))}
  {a : P} {r : Fin 4 → ℝ} {ε : ℝ}

/-- A square cut with three active sides; other kept labels can meet only the closing side. -/
structure PathCut (C : ContractedBondNet (K ⊕ (P × Fin 2))) (endB endW : P → K) (a : P) : Prop where
  /-- The full set of labels is embedded. -/
  inj : Function.Injective C.term
  /-- The two endpoints differ. -/
  ne : endB a ≠ endW a
  /-- Each colour meets only its side. -/
  square : IsSquareCut C (quadEmb endB endW a)
  /-- All three path sides have positive bias. -/
  pos : ∀ j : Fin 3, 0 < sideBias C (quadEmb endB endW a) j.castSucc
  /-- A third kept label has no incidence in the first three colours. -/
  outside : ∀ i, i ≠ endB a → i ≠ endW a → ∀ e, C.term (.inl i) ∈ C.net.members e →
    squareSide C (quadEmb endB endW a) e = 3

private theorem outside_of_tests (ht : Function.Injective C.term) (hne : endB a ≠ endW a)
    (hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) (1 / 16)) (hε : ε ≤ 1 / 32)
    (h : PassesPathTests endB endW (C.net.termLaw C.term C.bias) a r ε)
    (hc : IsSquareCut C (quadEmb endB endW a))
    (i : K) (hib : i ≠ endB a) (hiw : i ≠ endW a) (e : C.E)
    (he : C.term (.inl i) ∈ C.net.members e) : squareSide C (quadEmb endB endW a) e = 3 := by
  let q := quadEmb endB endW a
  let μ := C.net.termLaw C.term C.bias
  have hi : Sum.inl i ∉ Set.range q := fun hi' =>
    ((inl_mem_range_quadEmb _ _).mp hi').elim hib hiw
  have hsmall (x y) (hxy : x ≠ y) : connProb μ (q x) (q y) ≤ 1 / 8 := by
    rw [← connProb_lawComap]; exact connProb_le_of_close_square hr hε h.close hxy
  have hb := bounds_of_colour ht (quadEmb_injective hne) hc hi he hsmall
  obtain ⟨hs, hl, hr'⟩ := h.side i hib hiw
  generalize squareSide C (quadEmb endB endW a) e = k at hb ⊢
  fin_cases k
  · exact (not_lt_of_ge (hb 0 1 3 (by decide) (by decide) (by decide) (by decide)).split hl).elim
  · have h₀ := (hb 1 2 0 (by decide) (by decide) (by decide) (by decide)).weak
    have h₃ := (hb 1 2 3 (by decide) (by decide) (by decide) (by decide)).weak
    have hnn := nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _
      (C.net.termLaw_mem_bondLaws C.isBond C.term C.isBias))
    have hu : 0 ≤ connProb μ (.inl i) (q 1) := lawProb_nonneg hnn _
    have hv : 0 ≤ connProb μ (.inl i) (q 2) := lawProb_nonneg hnn _
    have hsum := add_le_add h₀ h₃
    exact (not_lt_of_ge (hsum.trans (show _ ≤ connProb μ (.inl i) (q 1) +
        connProb μ (.inl i) (q 2) by linarith only [hu, hv])) hs).elim
  · exact (not_lt_of_ge (hb 3 2 0 (by decide) (by decide) (by decide) (by decide)).split hr').elim
  · rfl

/-- Recover the cut and all four local estimates directly in the original realization. -/
theorem PassesPathTests.pathCut (ht : Function.Injective C.term) (hne : endB a ≠ endW a)
    (hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) (1 / 16)) (hε : ε ≤ 1 / 32)
    (hpos : ∀ j : Fin 3, 2 * ε < r j.castSucc)
    (h : PassesPathTests endB endW (C.net.termLaw C.term C.bias) a r ε) :
    PathCut C endB endW a ∧ ∀ j, |sideBias C (quadEmb endB endW a) j - r j| ≤ 2 * ε := by
  have hi := ht.comp (quadEmb_injective hne)
  have hc := isSquareCut_of_diagZero C _ hi h.diag₀₂ h.diag₁₃
  have hclose := h.close
  rw [hc.law_eq hi] at hclose
  have hd := bias_dist_le_of_close_square hr (isBias_sideBias C _) hε hclose
  refine ⟨⟨ht, hne, hc, fun j => ?_, outside_of_tests ht hne hr hε h hc⟩, hd⟩
  linarith only [(abs_le.mp (hd j.castSucc)).1, hpos j]

end Percolation.BondPair
