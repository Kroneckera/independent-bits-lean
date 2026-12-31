/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.PrivatePaths.Components

/-!
# Disjointness of the recovered paths

The first three colours form one piece after cutting at the kept labels. A middle edge
witnesses this: its piece touches both private labels, and every other selected piece touches
at least one of them. A common edge would therefore force the same unordered pair of ends.
See `GUIDE.md` §10, pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {K P : Type*} (C : ContractedBondNet (K ⊕ (P × Fin 2))) (endB endW : P → K) (a : P)

/-- The edges of the three path colours, leaving out the closing side. -/
def pathEdges : Set C.E := {e | squareSide C (quadEmb endB endW a) e ≠ 3}

/-- Membership means contact with at least one private label. -/
theorem mem_pathEdges (e : C.E) : e ∈ pathEdges C endB endW a ↔
    C.net.EdgeContact (C.term ∘ quadEmb endB endW a) e 1 ∨
    C.net.EdgeContact (C.term ∘ quadEmb endB endW a) e 2 := by
  classical
  simp only [pathEdges, Set.mem_ofPred_eq, squareSide]
  split_ifs <;> simp_all

/-- Membership in the middle side means contact with both private labels. -/
theorem squareSide_eq_one_iff (e : C.E) : squareSide C (quadEmb endB endW a) e = 1 ↔
    C.net.EdgeContact (C.term ∘ quadEmb endB endW a) e 1 ∧
    C.net.EdgeContact (C.term ∘ quadEmb endB endW a) e 2 := by
  classical
  unfold squareSide
  dsimp only
  split_ifs <;> simp_all

variable {C endB endW a} {b : P}

/-- All edges at either private label belong to this path. -/
theorem mem_pathEdges_of_incident {s : Fin 2} {e : C.E}
    (he : C.term (.inr (a, s)) ∈ C.net.members e) : e ∈ pathEdges C endB endW a := by
  rw [mem_pathEdges]
  fin_cases s
  · exact .inl (C.net.edgeContact_of_mem _ he)
  · exact .inr (C.net.edgeContact_of_mem _ he)

/-- Edges of the same path cannot meet an edge of its complement except at a kept vertex. -/
theorem pathEdges_closedOff (C : ContractedBondNet (K ⊕ (P × Fin 2))) (endB endW : P → K) (a : P) :
    C.net.ClosedOff (C.term ∘ Sum.inl) (pathEdges C endB endW a) := by
  intro v hv e he f hf
  by_cases ho : v ∈ Set.range (C.term ∘ quadEmb endB endW a)
  · obtain ⟨j, rfl⟩ := ho
    fin_cases j
    · exact (hv ⟨endB a, rfl⟩).elim
    · exact iff_of_true (mem_pathEdges_of_incident (s := 0) he)
        (mem_pathEdges_of_incident (s := 0) hf)
    · exact iff_of_true (mem_pathEdges_of_incident (s := 1) he)
        (mem_pathEdges_of_incident (s := 1) hf)
    · exact (hv ⟨endW a, rfl⟩).elim
  exact not_congr (congrArg (· = 3) (squareSide_eq C _ ho he hf) |>.to_iff)

namespace PathCut

/-- Any kept label incident to a path edge is one of its two ends. -/
theorem endpoint (h : PathCut C endB endW a) {i : K} {e : C.E}
    (he : e ∈ pathEdges C endB endW a) (hi : C.term (.inl i) ∈ C.net.members e) :
    i ∈ s(endB a, endW a) := by
  rw [Sym2.mem_iff]
  by_contra! hn
  exact he (h.outside i hn.1 hn.2 e hi)

private theorem closed_inter (h : PathCut C endB endW a) {S : Set C.E}
    (hs : C.net.ClosedOff (C.term ∘ Sum.inl) S) :
    C.net.ClosedOff (C.term ∘ quadEmb endB endW a) (pathEdges C endB endW a ∩ S) := by
  intro v hv e he f hf
  by_cases hk : v ∈ Set.range (C.term ∘ Sum.inl)
  · obtain ⟨i, rfl⟩ := hk
    have hout (g) (hg : C.term (.inl i) ∈ C.net.members g) : g ∉ pathEdges C endB endW a := by
      intro hmem
      rcases Sym2.mem_iff.mp (h.endpoint hmem hg) with rfl | rfl
      · exact hv ⟨0, rfl⟩
      · exact hv ⟨3, rfl⟩
    exact iff_of_false (fun h => hout e he h.1) (fun h => hout f hf h.1)
  exact and_congr (pathEdges_closedOff C endB endW a v hk e he f hf) (hs v hk e he f hf)

private theorem follow_to_middle (h : PathCut C endB endW a) {S : Set C.E}
    (hs : C.net.ClosedOff (C.term ∘ Sum.inl) S) {e m : C.E}
    (he : e ∈ pathEdges C endB endW a) (hes : e ∈ S)
    (hm : squareSide C (quadEmb endB endW a) m = 1) : m ∈ S := by
  by_contra hn
  have hsc : C.net.ClosedOff (C.term ∘ Sum.inl) Sᶜ :=
    fun v hv f hf g hg => not_congr (hs v hv f hf g hg)
  have hm' : m ∈ pathEdges C endB endW a := ne_of_eq_of_ne hm (by decide)
  have both := (squareSide_eq_one_iff C endB endW a m).mp hm
  let t := C.term ∘ quadEmb endB endW a
  have conflict (j : Fin 4) (hj : t j ∉ Set.range (C.term ∘ Sum.inl))
      (he' : C.net.EdgeContact t e j) (hm'' : C.net.EdgeContact t m j) : False := by
    obtain ⟨f, ⟨-, hf⟩, hvf⟩ := he' _ (h.closed_inter hs) ⟨he, hes⟩
    obtain ⟨g, ⟨-, hg⟩, hvg⟩ := hm'' _ (h.closed_inter hsc) ⟨hm', hn⟩
    exact hg ((hs _ hj f hvf g hvg).mp hf)
  have hout (s : Fin 2) : C.term (.inr (a, s)) ∉ Set.range (C.term ∘ Sum.inl) := by
    rintro ⟨i, hi⟩; exact Sum.inl_ne_inr (h.inj hi)
  rcases (mem_pathEdges C endB endW a e).mp he with h₁ | h₂
  · exact conflict 1 (hout 0) h₁ both.1
  · exact conflict 2 (hout 1) h₂ both.2

/-- A separated set of edges containing any edge of this path contains the whole path. -/
theorem subset_of_mem (h : PathCut C endB endW a) {S : Set C.E}
    (hs : C.net.ClosedOff (C.term ∘ Sum.inl) S) {e : C.E}
    (he : e ∈ pathEdges C endB endW a) (hes : e ∈ S) : pathEdges C endB endW a ⊆ S := by
  obtain ⟨m, hm, -⟩ := exists_side_incident (h.inj.comp (quadEmb_injective h.ne))
    (h.pos 1) (.inl rfl)
  have hm' := h.follow_to_middle hs he hes hm
  intro f hf
  by_contra hn
  have hsc : C.net.ClosedOff (C.term ∘ Sum.inl) Sᶜ :=
    fun v hv f hf g hg => not_congr (hs v hv f hf g hg)
  exact h.follow_to_middle hsc hf hn hm hm'

/-- A common edge forces equality of the unordered endpoint pairs. -/
theorem pair_eq_of_mem (ha : PathCut C endB endW a) (hb : PathCut C endB endW b)
    {e : C.E} (he : e ∈ pathEdges C endB endW a) (hf : e ∈ pathEdges C endB endW b) :
    s(endB a, endW a) = s(endB b, endW b) := by
  have hsub := ha.subset_of_mem (pathEdges_closedOff C endB endW b) he hf
  have hi := ha.inj.comp (quadEmb_injective ha.ne)
  obtain ⟨f, h₀, hB⟩ := exists_side_incident hi (ha.pos 0) (.inl rfl)
  obtain ⟨g, h₂, hW⟩ := exists_side_incident hi (ha.pos 2) (.inr rfl)
  exact ((Sym2.mem_and_mem_iff ha.ne).mp
    ⟨hb.endpoint (hsub (show f ∈ pathEdges C endB endW a from
        ne_of_eq_of_ne h₀ (by decide))) hB,
     hb.endpoint (hsub (show g ∈ pathEdges C endB endW a from
        ne_of_eq_of_ne h₂ (by decide))) hW⟩).symm

/-- No label except the two ends and the two private labels meets this path. -/
theorem touches_only (h : ∀ a, PathCut C endB endW a)
    (hinj : Function.Injective fun a => s(endB a, endW a)) {e : C.E}
    (he : e ∈ pathEdges C endB endW a) {x} (hx : C.term x ∈ C.net.members e) :
    x ∈ Set.range (quadEmb endB endW a) := by
  rcases x with i | ⟨b, s⟩
  · exact (inl_mem_range_quadEmb _ _).mpr (Sym2.mem_iff.mp ((h a).endpoint he hx))
  · have hab : a = b := hinj ((h a).pair_eq_of_mem (h b) he (mem_pathEdges_of_incident hx))
    subst b
    fin_cases s
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The first three colours induce the reference chain on the four labels. -/
theorem chain_trace (h : PathCut C endB endW a) :
    let q := quadEmb endB endW a
    C.net.edgeLaw (C.term ∘ q) C.bias (pathEdges C endB endW a) =
      chainLaw (fun j => sideBias C q j.castSucc) := by
  intro q
  have hi := h.inj.comp (quadEmb_injective h.ne)
  have h₀ := sideEdges_split C q (A := {k | k ≠ 3}) (B := {0}) (D := {1, 2})
    (by decide) (by decide)
  have h₁ := sideEdges_split C q (A := {1, 2}) (B := {1}) (D := {2}) (by decide) (by decide)
  rw [h₁, h.square.side_law hi, h.square.side_law hi, h.square.side_law hi] at h₀
  exact h₀

/-- The full-label law of the recovered piece is that of a single independent path. -/
theorem law_eq_singlePathLaw [Finite K] [Finite P] (h : ∀ a, PathCut C endB endW a)
    (hinj : Function.Injective fun a => s(endB a, endW a)) (a : P) :
    C.net.edgeLaw C.term C.bias (pathEdges C endB endW a) =
      singlePathLaw endB endW a (fun j => sideBias C (quadEmb endB endW a) j.castSucc) := by
  rw [singlePathLaw_eq_lawMap, ← (h a).chain_trace]
  exact C.net.edgeLaw_eq_lawMap _ _ (h a).inj (quadEmb_injective (h a).ne)
    (fun _ hx _ he hm => hx (touches_only h hinj he hm))

end PathCut

end Percolation.BondPair
