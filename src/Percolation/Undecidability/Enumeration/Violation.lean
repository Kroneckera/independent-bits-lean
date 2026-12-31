/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.ComputablePred
public import ComputableAnalysis.Computability.Witness
public import Percolation.Undecidability.Enumeration.DenseSequence
public import Percolation.Undecidability.Enumeration.GridLaws
public import Percolation.Undecidability.Reduction.Basic

/-!
# Polynomials negative somewhere on a law space form a computably enumerable set

Outline: `GUIDE.md` §10.2. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3.

A *network without probabilities* with the terminals `0, …, n - 1` is given by the number `h` of its
hidden vertices `n, …, n + h - 1` and by the list `M` of the member lists of its hyperedges. Let `𝒢`
be a decidable set of such networks. The *laws of `𝒢`* are all laws of the partition of the
terminals that arise when the hyperedges of a member of `𝒢` get any probabilities (`classLaws`).

* `exists_computable_dense_classLaws`: if there is a law of `𝒢`, some algorithm prints an infinite
  sequence of rational laws of `𝒢` that is dense in the set of all laws of `𝒢`. The law of a network
  is continuous in the biases, so the laws at the biases `a / (G + 1)` are dense
  (`Network.exists_grid_termLaw_mem`), and these are computed exactly.
* `rePred_exists_mem_closure_classLaws_eval_neg`: so the integer polynomials that are negative at
  some law of `𝒢`, or at a limit of such laws, form a computably enumerable set.

This applies to the networks with hyperedges of at most `k` members
(`rePred_exists_mem_closure_rankLaws_eval_neg`; bond networks are the case `k = 2`), to all networks
(`rePred_exists_mem_closure_hyperLaws_eval_neg`), to the bond networks without an edge between two
hidden vertices (`rePred_exists_mem_hubLaws_eval_neg`), and to site percolation
(`rePred_exists_mem_siteLaws_eval_neg`).
-/

@[expose] public section

open BernoulliCube Filter Set Topology
open PosetLaws.Undecidability (RatVec)
open scoped Percolation.Partitions Percolation.Codes
open PosetLaws

namespace Percolation

/-! ### Density of the grid biases -/

/-- **Grid biases are dense**: an open set of laws that contains the law of a network at the
biases `p` contains its law at some biases `a e / (G + 1)` with `a e ≤ G + 1`. -/
theorem Network.exists_grid_termLaw_mem {V E T : Type*} [Fintype E] [DecidableEq E]
    (N : Network V E) (t : T → V) {p : E → ℝ} (hp : IsBias p) {U : Set (Setoid T → ℝ)}
    (hU : IsOpen U) (h : N.termLaw t p ∈ U) :
    ∃ (G : ℕ) (a : E → ℕ), (∀ e, a e ≤ G + 1) ∧ N.termLaw t (fun e => (a e : ℝ) / (G + 1)) ∈ U := by
  set a : ℕ → E → ℕ := fun G e => ⌊p e * (G + 1)⌋₊
  have hlim : Tendsto (fun G : ℕ => fun e => (a G e : ℝ) / (G + 1)) atTop (𝓝 p) :=
    tendsto_pi_nhds.2 fun e => (tendsto_nat_floor_mul_div_atTop (hp e).1).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨G, hG⟩ :=
    ((((N.continuous_termLaw t).tendsto p).comp hlim).eventually (hU.mem_nhds h)).exists
  refine ⟨G, a G, fun e => Nat.floor_le_of_le ?_, hG⟩
  push_cast
  exact mul_le_of_le_one_left (by positivity) (hp e).2

/-! ### The laws of a decidable set of networks -/

open NetCode

/-- The laws of the partition of `n` terminals in the networks of the set `𝒢`. A network is given by
the number `h` of its hidden vertices and the list of the member lists of its hyperedges, whose
entries are numbers below `n + h`. -/
def classLaws (n : ℕ) (𝒢 : ℕ × List (List ℕ) → Prop) : Set (Setoid (Fin n) → ℝ) :=
  {ν | ∃ (h : ℕ) (M : List (List ℕ)) (p : Fin M.length → ℝ), (∀ l ∈ M, ∀ v ∈ l, v < n + h) ∧
    𝒢 (h, M) ∧ IsBias p ∧ ν = (ofMemberLists n h M.length M).termLaw Sum.inl p}

/-- **Counterexamples are found, for networks.** Let `𝒢` be a decidable set of networks without
probabilities, all with `n` terminals, that has a law. Some algorithm prints an infinite sequence of
rational laws of `𝒢` that is dense in the set of all laws of `𝒢`. -/
theorem exists_computable_dense_classLaws {n : ℕ} {𝒢 : ℕ × List (List ℕ) → Prop}
    (h𝒢 : ComputablePred 𝒢) (hne : (classLaws n 𝒢).Nonempty) :
    ∃ v : ℕ → RatVec ℕ, Computable v ∧ (∀ i, (v i).onPartitions n ∈ classLaws n 𝒢) ∧
      classLaws n 𝒢 ⊆ closure (range fun i => (v i).onPartitions n) := by
  -- a network of the set `x.1`, numerators `x.2.1` of the biases, and the denominator `x.2.2 + 1`
  let T : (ℕ × List (List ℕ)) × List ℕ × ℕ → Prop := fun x =>
    𝒢 x.1 ∧ (∀ l ∈ x.1.2, ∀ v ∈ l, v < n + x.1.1) ∧ ∀ a ∈ x.2.1, a ≤ x.2.2 + 1
  let g : (ℕ × List (List ℕ)) × List ℕ × ℕ → RatVec ℕ := fun x =>
    gridVec n x.1.1 x.1.2.length x.2.2 x.1.2 x.2.1
  have hT : ComputablePred T := by
    refine ComputablePred.and
      (ComputablePred.comp h𝒢 Computable.fst) (PrimrecPred.computablePred ?_)
    refine PrimrecPred.and ?_ ?_
    · have h₁ : PrimrecRel fun (l : List ℕ) (r : ℕ) => ∀ v ∈ l, v < r :=
        PrimrecRel.forall_mem_list Primrec.nat_lt
      exact (PrimrecRel.forall_mem_list h₁).comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_add.comp (Primrec.const n) (Primrec.fst.comp Primrec.fst))
    · exact (PrimrecRel.forall_mem_list Primrec.nat_le).comp (Primrec.fst.comp Primrec.snd)
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
  have hg : Computable g := by
    have hM : Primrec fun x : (ℕ × List (List ℕ)) × List ℕ × ℕ => x.1.2 :=
      Primrec.snd.comp Primrec.fst
    exact (primrec_gridVec (Primrec.const n) (Primrec.fst.comp Primrec.fst)
      (Primrec.list_length.comp hM) (Primrec.snd.comp Primrec.snd) hM
      (Primrec.fst.comp Primrec.snd)).to_comp
  -- the listed vectors are laws of the set
  have hmem (x) (hx : T x) : (g x).onPartitions n ∈ classLaws n 𝒢 := by
    refine ⟨x.1.1, x.1.2, fun e => (x.2.1.getD e 0 : ℝ) / (x.2.2 + 1), hx.2.1, hx.1,
      isBias_natCast_div fun e => ?_, onPartitions_gridVec hx.2.1 _ _⟩
    rcases lt_or_ge (e : ℕ) x.2.1.length with he | he
    · rw [List.getD_eq_getElem _ _ he]
      exact hx.2.2 _ (List.getElem_mem he)
    · rw [List.getD_eq_default _ _ he]
      exact Nat.zero_le _
  -- and every open set that contains a law of the set contains a listed vector
  have hdense (ν) (hν : ν ∈ classLaws n 𝒢) (U : Set (Setoid (Fin n) → ℝ)) (hU : IsOpen U)
      (hνU : ν ∈ U) : ∃ x, T x ∧ (g x).onPartitions n ∈ U := by
    obtain ⟨h, M, p, hM, hG, hp, rfl⟩ := hν
    obtain ⟨G, a, ha, hGU⟩ := Network.exists_grid_termLaw_mem _ Sum.inl hp hU hνU
    refine ⟨((h, M), List.ofFn a, G), ⟨hG, hM, fun b hb => ?_⟩, ?_⟩
    · obtain ⟨e, rfl⟩ := List.mem_ofFn.1 hb
      exact ha e
    · simp only [g]
      rw [onPartitions_gridVec hM]
      simpa using hGU
  obtain ⟨ν₀, hν₀⟩ := hne
  obtain ⟨x₀, hx₀, -⟩ := hdense ν₀ hν₀ univ isOpen_univ (mem_univ _)
  obtain ⟨v, hv, hrange⟩ := hT.exists_computable_range_eq_image ⟨x₀, hx₀⟩ hg
  refine ⟨v, hv, fun i => ?_, fun ν hν => mem_closure_iff.2 fun U hU hνU => ?_⟩
  · obtain ⟨x, hx, hxi⟩ := hrange.subset (mem_range_self i)
    exact hxi ▸ hmem x hx
  · obtain ⟨x, hx, hxU⟩ := hdense ν hν U hU hνU
    obtain ⟨i, hi⟩ := hrange.superset (mem_image_of_mem g hx)
    exact ⟨_, by simpa only [hi] using hxU, i, rfl⟩

/-- **Violations on the laws of a decidable set of networks are confirmed**: the integer polynomials
that are negative at some limit of laws of `𝒢` form a computably enumerable set. By continuity
these are the polynomials that are negative at some law of `𝒢`. -/
theorem rePred_exists_mem_closure_classLaws_eval_neg {n : ℕ} {𝒢 : ℕ × List (List ℕ) → Prop}
    (h𝒢 : ComputablePred 𝒢) :
    REPred fun Q : PolyList (Setoid (Fin n)) => ∃ μ ∈ closure (classLaws n 𝒢), Q.eval μ < 0 := by
  rcases (classLaws n 𝒢).eq_empty_or_nonempty with h0 | hne
  · refine (ComputablePred.to_re (p := fun _ : PolyList (Setoid (Fin n)) => False)
      ⟨inferInstance, Computable.const false⟩).of_eq fun Q => ?_
    simp [h0]
  · obtain ⟨v, hv, hvV, hd⟩ := exists_computable_dense_classLaws h𝒢 hne
    have hread (i : ℕ) : ((v i).comap (partitionCode (n := n))).toFun = (v i).onPartitions n :=
      RatVec.toFun_comap_partitionCode n (v i)
    have h := rePred_exists_mem_closure_eval_neg_of_dense (α := Unit)
      (V := fun _ => classLaws n 𝒢) (v := fun _ i => (v i).comap (partitionCode (n := n)))
      ((PosetLaws.Undecidability.primrec_ratVec_comap partitionCode).to_comp.comp
        (hv.comp Computable.snd)).to₂
      (fun _ i => (hread i).symm ▸ hvV i) fun _ => by simpa only [hread] using hd
    exact h.preimage ((Computable.const ()).pair Computable.id)

/-! ### The classes of laws -/

variable {n h m : ℕ}

/-- Every network on numbered vertices is given by the member lists of its hyperedges. -/
theorem NetCode.exists_ofMemberLists_eq (N : Network (Fin n ⊕ Fin h) (Fin m)) :
    ∃ M : List (List ℕ), M.length = m ∧ (∀ l ∈ M, ∀ v ∈ l, v < n + h) ∧
      ofMemberLists n h m M = N ∧ ∀ l ∈ M, ∃ e, l.length = (N.members e).card ∧
        (l.filter fun v => decide (n ≤ v)).length =
          ((N.members e).filter fun v => v.isRight).card := by
  choose S hS hlen hlt hhid using fun e => exists_decode_eq (N.members e)
  refine ⟨List.ofFn S, List.length_ofFn, List.forall_mem_ofFn_iff.2 hlt, ?_,
    List.forall_mem_ofFn_iff.2 fun e => ⟨e, hlen e, hhid e⟩⟩
  ext e
  rw [ofMemberLists_members, ← hS e]
  simp

/-- The member list of a hyperedge belongs to the list of all member lists. -/
private theorem getD_mem (M : List (List ℕ)) (e : Fin M.length) : M.getD e [] ∈ M := by
  rw [List.getD_eq_getElem _ _ e.isLt]
  exact List.getElem_mem _

/-- The laws of networks with hyperedges of at most `k` members as laws of a set of networks. -/
theorem rankLaws_eq_classLaws (n k : ℕ) :
    rankLaws (Fin n) k = classLaws n fun x => ∀ l ∈ x.2, l.length ≤ k := by
  ext ν
  constructor
  · rintro ⟨h, m, N, p, hN, hp, rfl⟩
    obtain ⟨M, rfl, hM, rfl, hlen⟩ := exists_ofMemberLists_eq N
    exact ⟨h, M, p, hM, fun l hl => let ⟨e, he, _⟩ := hlen l hl; he.trans_le (hN e), hp, rfl⟩
  · rintro ⟨h, M, p, hM, hG, hp, rfl⟩
    exact ⟨h, _, _, p, fun e => (card_decode_le _).trans (hG _ (getD_mem M e)), hp, rfl⟩

/-- The laws of all networks as laws of a set of networks. -/
theorem hyperLaws_eq_classLaws (n : ℕ) : hyperLaws (Fin n) = classLaws n fun _ => True := by
  ext ν
  constructor
  · rintro ⟨h, m, N, p, hp, rfl⟩
    obtain ⟨M, rfl, hM, rfl, -⟩ := exists_ofMemberLists_eq N
    exact ⟨h, M, p, hM, trivial, hp, rfl⟩
  · rintro ⟨h, M, p, -, -, hp, rfl⟩
    exact ⟨h, _, _, p, hp, rfl⟩

/-- The laws of bond networks without an edge between two hidden vertices as laws of a set of
networks. -/
theorem hubLaws_eq_classLaws (n : ℕ) : hubLaws (Fin n) = classLaws n fun x =>
    ∀ l ∈ x.2, l.length ≤ 2 ∧ (l.filter fun v => decide (n ≤ v)).length ≤ 1 := by
  ext ν
  constructor
  · rintro ⟨h, m, N, p, hN, hN', hp, rfl⟩
    obtain ⟨M, rfl, hM, rfl, hlen⟩ := exists_ofMemberLists_eq N
    refine ⟨h, M, p, hM, fun l hl => ?_, hp, rfl⟩
    obtain ⟨e, he, he'⟩ := hlen l hl
    exact ⟨he.trans_le (hN e), he'.trans_le (hN' e)⟩
  · rintro ⟨h, M, p, hM, hG, hp, rfl⟩
    exact ⟨h, _, _, p, fun e => (card_decode_le _).trans (hG _ (getD_mem M e)).1,
      fun e => (card_filter_isRight_decode_le _).trans (hG _ (getD_mem M e)).2, hp, rfl⟩

/-- **Violation on the closure of the laws with hyperedges of at most `k` members is computably
enumerable.** -/
theorem rePred_exists_mem_closure_rankLaws_eval_neg (n k : ℕ) :
    REPred fun Q : PolyList (Setoid (Fin n)) =>
      ∃ μ ∈ closure (rankLaws (Fin n) k), Q.eval μ < 0 := by
  have h : PrimrecPred fun l : List ℕ => l.length ≤ k :=
    Primrec.nat_le.comp Primrec.list_length (Primrec.const k)
  rw [rankLaws_eq_classLaws]
  exact rePred_exists_mem_closure_classLaws_eval_neg
    (h.forall_mem_list.comp Primrec.snd).computablePred

/-- **Violation on the closure of the laws of hyperedge networks is computably enumerable.** -/
theorem rePred_exists_mem_closure_hyperLaws_eval_neg (n : ℕ) :
    REPred fun Q : PolyList (Setoid (Fin n)) =>
      ∃ μ ∈ closure (hyperLaws (Fin n)), Q.eval μ < 0 := by
  rw [hyperLaws_eq_classLaws]
  exact rePred_exists_mem_closure_classLaws_eval_neg ⟨inferInstance, Computable.const true⟩

/-- **Violation on the laws of bond networks without an edge between two hidden vertices is
computably enumerable.** -/
theorem rePred_exists_mem_hubLaws_eval_neg (n : ℕ) :
    REPred fun Q : PolyList (Setoid (Fin n)) => ∃ μ ∈ hubLaws (Fin n), Q.eval μ < 0 := by
  have hf : Primrec₂ fun (l : List ℕ) (n : ℕ) => l.filter fun v => decide (n ≤ v) :=
    PrimrecRel.listFilter (R := fun v n : ℕ => n ≤ v) (Primrec.nat_le.comp Primrec.snd Primrec.fst)
  have h : PrimrecPred fun l : List ℕ =>
      l.length ≤ 2 ∧ (l.filter fun v => decide (n ≤ v)).length ≤ 1 :=
    (Primrec.nat_le.comp Primrec.list_length (Primrec.const 2)).and (Primrec.nat_le.comp
      (Primrec.list_length.comp (hf.comp Primrec.id (Primrec.const n))) (Primrec.const 1))
  have h' := rePred_exists_mem_closure_classLaws_eval_neg (n := n)
    (h.forall_mem_list.comp Primrec.snd).computablePred
  rw [← hubLaws_eq_classLaws] at h'
  exact h'.of_eq fun Q =>
    exists_mem_lt_zero_iff_of_subset_closure Q.continuous_eval subset_closure subset_rfl

/-- **Violation on the laws of site percolation is computably enumerable.** -/
theorem rePred_exists_mem_siteLaws_eval_neg (n : ℕ) :
    REPred fun Q : PolyList (Setoid (Fin n)) => ∃ μ ∈ siteLaws (Fin n), Q.eval μ < 0 := by
  refine (rePred_exists_mem_closure_hyperLaws_eval_neg n).of_eq fun Q => ?_
  rw [← siteLaws_eq_hyperLaws]
  exact exists_mem_lt_zero_iff_of_subset_closure Q.continuous_eval subset_closure subset_rfl

end Percolation
