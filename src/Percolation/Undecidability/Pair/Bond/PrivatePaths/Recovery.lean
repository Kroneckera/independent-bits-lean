/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.PrivatePaths.Colours
public import Percolation.Undecidability.Pair.Bond.PrivatePaths.Marginals

/-!
# Simultaneous recovery of private paths

The laws on the disjoint path pieces combine independently. In the remaining network all
private labels are isolated, so its law is the image of a law on the kept labels. The local
bias estimates survive this assembly unchanged. See `GUIDE.md` §10, pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {K P : Type*}
  {endB endW : P → K} {C : ContractedBondNet (K ⊕ (P × Fin 2))}

private def pathUnion (C : ContractedBondNet (K ⊕ (P × Fin 2))) (endB endW : P → K)
    (A : Set P) : Set C.E := {e | ∃ a ∈ A, e ∈ pathEdges C endB endW a}

private theorem pathUnion_closedOff (C : ContractedBondNet (K ⊕ (P × Fin 2)))
    (endB endW : P → K) (A : Set P) :
    C.net.ClosedOff C.term (pathUnion C endB endW A) := by
  intro v hv e he f hf
  have hv' : v ∉ Set.range (C.term ∘ Sum.inl) := by
    rintro ⟨i, hi⟩; exact hv ⟨.inl i, hi⟩
  exact exists_congr fun a => and_congr_right fun _ =>
    pathEdges_closedOff C endB endW a v hv' e he f hf

private theorem pathUnion_insert [Finite K] [Finite P] (h : ∀ a, PathCut C endB endW a)
    (hinj : Function.Injective fun a => s(endB a, endW a)) {a : P} {A : Set P} (ha : a ∉ A) :
    C.net.edgeLaw C.term C.bias (pathUnion C endB endW (insert a A)) =
      lawJoin (C.net.edgeLaw C.term C.bias (pathEdges C endB endW a))
        (C.net.edgeLaw C.term C.bias (pathUnion C endB endW A)) := by
  have hd (e) (he : e ∈ pathEdges C endB endW a) (hf : e ∈ pathUnion C endB endW A) : False := by
    obtain ⟨b, hb, hf⟩ := hf
    exact ha ((show a = b from hinj ((h a).pair_eq_of_mem (h b) he hf)).symm ▸ hb)
  refine C.net.edgeLaw_split C.term C.bias ?_ hd ?_
  · intro e
    simp only [pathUnion, Set.mem_ofPred_eq, Set.mem_insert_iff, exists_eq_or_imp]
  · intro v hv e he hve f hf hvf
    exact hd e he ((pathUnion_closedOff C endB endW A v hv e hve f hvf).mpr hf)

private theorem pathUnion_law [Finite K] [DecidableEq K] [Fintype P] [DecidableEq P]
    (ht : Function.Injective C.term) (h : ∀ a, PathCut C endB endW a)
    (hinj : Function.Injective fun a => s(endB a, endW a)) (A : Set P) :
    C.net.edgeLaw C.term C.bias (pathUnion C endB endW A) =
      selectedPathsLaw endB endW (fun a j => sideBias C (quadEmb endB endW a) j.castSucc) A := by
  classical
  induction A, Set.toFinite A using Set.Finite.induction_on with
  | empty =>
    rw [show pathUnion C endB endW ∅ = ∅ by ext; simp [pathUnion],
      Network.edgeLaw_empty _ _ _ ht, selectedPathsLaw_empty]
  | @insert a A ha _ ih =>
    rw [pathUnion_insert h hinj ha, PathCut.law_eq_singlePathLaw h hinj, ih,
      selectedPathsLaw_insert _ _ _ ha]

private theorem complement_law [Finite K] [Finite P] (ht : Function.Injective C.term)
    (endB endW : P → K) :
    let S := (pathUnion C endB endW Set.univ)ᶜ
    C.net.edgeLaw C.term C.bias S = lawMap Sum.inl
      (C.net.edgeLaw (C.term ∘ Sum.inl) C.bias S) := by
  intro S
  refine C.net.edgeLaw_eq_lawMap _ _ ht Sum.inl_injective ?_
  rintro (i | ⟨a, s⟩) hx e he hm
  · exact hx ⟨i, rfl⟩
  · exact he ⟨a, trivial, mem_pathEdges_of_incident hm⟩

variable [Finite K] [DecidableEq K] [Fintype P] [DecidableEq P]

/-- Reassemble the network from its path cuts. The background is exactly the restriction to
kept labels after removing the union of all selected pieces, even for an empty path family. -/
theorem PathCut.exists_background (ht : Function.Injective C.term)
    (h : ∀ a, PathCut C endB endW a) (hinj : Function.Injective fun a => s(endB a, endW a)) :
    ∃ μ₀ ∈ bondLaws K, C.net.termLaw C.term C.bias = addPrivatePaths endB endW
      (fun a j => sideBias C (quadEmb endB endW a) j.castSucc) μ₀ := by
  classical
  let S := pathUnion C endB endW Set.univ
  refine ⟨_, C.net.edgeLaw_mem_bondLaws (C.term ∘ Sum.inl) C.bias C.isBond C.isBias Sᶜ, ?_⟩
  have hs := C.net.edgeLaw_split C.term C.bias (S := Set.univ) (A := Sᶜ) (B := S)
    (fun e => iff_of_true trivial (em (e ∈ S)).symm) (fun _ he => he)
    (fun v hv e he hve f hf hvf =>
      he ((pathUnion_closedOff C endB endW Set.univ v hv e hve f hvf).mpr hf))
  rw [Network.edgeLaw_univ] at hs
  rw [hs, addPrivatePaths, ← selectedPathsLaw_univ, ← pathUnion_law ht h hinj]
  exact congrArg (fun μ => lawJoin μ _) (complement_law ht endB endW)

/-- Simultaneous recovery from four-label square tests and strict side comparisons, with
coordinate error at most twice the corresponding reading error. -/
theorem PassesPathTests.exists_eq_addPrivatePaths {endB endW : P → K}
    (hne : ∀ a, endB a ≠ endW a) (hinj : Function.Injective fun a => s(endB a, endW a))
    {μ : Setoid (K ⊕ (P × Fin 2)) → ℝ} (hμ : μ ∈ bondLaws (K ⊕ (P × Fin 2)))
    (hlt : ∀ x y, x ≠ y → connProb μ x y < 1) {r : P → Fin 4 → ℝ} {ε : P → ℝ}
    (hr : ∀ a j, r a j ∈ Set.Icc (0 : ℝ) (1 / 16)) (hε : ∀ a, ε a ∈ Set.Icc (0 : ℝ) (1 / 32))
    (hεr : ∀ a (j : Fin 3), 2 * ε a < r a j.castSucc)
    (h : ∀ a, PassesPathTests endB endW μ a (r a) (ε a)) :
    ∃ μ₀ ∈ bondLaws K, ∃ r' : P → Fin 3 → ℝ,
      (∀ a j, r' a j ∈ Set.Icc (0 : ℝ) 1 ∧ |r' a j - r a j.castSucc| ≤ 2 * ε a) ∧
      μ = addPrivatePaths endB endW r' μ₀ := by
  obtain ⟨C, rfl⟩ := exists_contractedBondNet hμ
  have ht := C.term_injective hlt
  have cuts (a) := (h a).pathCut ht (hne a) (hr a) (hε a).2 (hεr a)
  obtain ⟨μ₀, h₀, he⟩ := PathCut.exists_background ht (fun a => (cuts a).1) hinj
  exact ⟨μ₀, h₀, _, fun a j => ⟨isBias_sideBias C _ j.castSucc, (cuts a).2 j.castSucc⟩, he⟩

end Percolation.BondPair
