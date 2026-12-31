/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.Compactness.CodedPosets
public import Percolation.Undecidability.Enumeration.NetCode

/-!
# Lists of the rational laws of small networks

Outline: `GUIDE.md` §10.1. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3.

The networks on `Fin n ⊕ Fin h` with `m` hyperedges are listed through the member lists of their
hyperedges (`List.listsOver`), and their laws at all biases `a e / (G + 1)`, `a e ≤ G + 1`,
through the vectors `NetCode.gridVec`.

* `gridLaws (n, k, h, m, G)` lists the vectors of all networks with hyperedges of at most `k`
  members. It is primitive recursive (`primrec_gridLaws`) and lists exactly the laws of these
  networks (`exists_network_of_mem_gridLaws`, `exists_mem_gridLaws`).
* `onPartitions_mem_rankLaws_of_mem_gridLaws`: the listed vectors are laws of the class, since
  `a e / (G + 1)` are biases (`isBias_natCast_div`).
* `hubMemberLists n h`: the member lists of the edges of bond networks without an edge between two
  hidden vertices.
-/

@[expose] public section

open BernoulliCube
open PosetLaws.Undecidability (RatVec)
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

namespace NetCode

variable {n h m : ℕ}

/-! ### Lists of networks -/

/-- The vectors `gridVec` of the networks whose member lists are chosen from `C`, at all
numerators `A e ≤ G + 1`. -/
def gridLawsOn (n h m G : ℕ) (C : List (List ℕ)) : List (RatVec ℕ) :=
  (C.listsOver m).flatMap fun M => ((List.range (G + 2)).listsOver m).map (gridVec n h m G M)

/-- Every vector of `gridLawsOn` is the law of a network whose member lists are chosen from
`C`. -/
theorem exists_of_mem_gridLawsOn {C : List (List ℕ)} (hC : ∀ l ∈ C, ∀ v ∈ l, v < n + h)
    {G : ℕ} {q : RatVec ℕ} (hq : q ∈ gridLawsOn n h m G C) :
    ∃ (M : List (List ℕ)) (a : Fin m → ℕ), (∀ e : Fin m, M.getD e [] ∈ C) ∧
      (∀ e, a e ≤ G + 1) ∧
        q.onPartitions n =
          (ofMemberLists n h m M).termLaw Sum.inl fun e => (a e : ℝ) / (G + 1) := by
  rw [gridLawsOn, List.mem_flatMap] at hq
  obtain ⟨M, hM, hq⟩ := hq
  rw [List.mem_map] at hq
  obtain ⟨A, hA, rfl⟩ := hq
  obtain ⟨hMl, hMC⟩ := List.mem_listsOver.1 hM
  obtain ⟨hAl, hAb⟩ := List.mem_listsOver.1 hA
  refine ⟨M, fun e => A.getD (e : ℕ) 0, fun e => ?_, fun e => ?_, ?_⟩
  · have hlt : (e : ℕ) < M.length := by rw [hMl]; exact e.isLt
    rw [List.getD_eq_getElem _ _ hlt]
    exact hMC _ (List.getElem_mem hlt)
  · have hlt : (e : ℕ) < A.length := by rw [hAl]; exact e.isLt
    change A.getD (e : ℕ) 0 ≤ G + 1
    rw [List.getD_eq_getElem _ _ hlt]
    have := List.mem_range.1 (hAb _ (List.getElem_mem hlt))
    omega
  · exact onPartitions_gridVec (fun l hl => hC l (hMC l hl)) G A

/-- The law of every network whose hyperedges are decoded from lists of `C` is listed by
`gridLawsOn`, at all numerators `a e ≤ G + 1`. -/
theorem exists_mem_gridLawsOn {C : List (List ℕ)} (hC : ∀ l ∈ C, ∀ v ∈ l, v < n + h)
    (N : Network (Fin n ⊕ Fin h) (Fin m)) (hN : ∀ e, ∃ l ∈ C, decode n h l = N.members e)
    {G : ℕ} (a : Fin m → ℕ) (ha : ∀ e, a e ≤ G + 1) :
    ∃ q ∈ gridLawsOn n h m G C,
      q.onPartitions n = N.termLaw Sum.inl fun e => (a e : ℝ) / (G + 1) := by
  choose l hlC hl using hN
  have hmem : ∀ t ∈ List.ofFn l, t ∈ C := by
    intro t ht
    obtain ⟨e, rfl⟩ := List.mem_ofFn.1 ht
    exact hlC e
  have hsmall : ∀ t ∈ List.ofFn a, t ∈ List.range (G + 2) := by
    intro t ht
    obtain ⟨e, rfl⟩ := List.mem_ofFn.1 ht
    exact List.mem_range.2 (Nat.lt_succ_of_le (ha e))
  refine ⟨gridVec n h m G (List.ofFn l) (List.ofFn a), ?_, ?_⟩
  · rw [gridLawsOn, List.mem_flatMap]
    refine ⟨List.ofFn l, List.mem_listsOver.2 ⟨List.length_ofFn, hmem⟩, ?_⟩
    rw [List.mem_map]
    exact ⟨List.ofFn a, List.mem_listsOver.2 ⟨List.length_ofFn, hsmall⟩, rfl⟩
  · rw [onPartitions_gridVec (fun t ht => hC t (hmem t ht)) G (List.ofFn a)]
    have hNet : ofMemberLists n h m (List.ofFn l) = N := by
      ext e
      rw [ofMemberLists_members, ← hl e]
      simp
    have hA : ∀ e : Fin m, (List.ofFn a).getD (e : ℕ) 0 = a e := by
      intro e
      simp
    rw [hNet]
    congr 1
    funext e
    rw [hA e]

/-- The lists of at most `k` vertex numbers below `r`. -/
def memberLists (r k : ℕ) : List (List ℕ) :=
  (List.range (k + 1)).flatMap (List.range r).listsOver

/-- `memberLists r k` lists exactly the lists of at most `k` numbers below `r`. -/
theorem mem_memberLists {r k : ℕ} {l : List ℕ} :
    l ∈ memberLists r k ↔ l.length ≤ k ∧ ∀ v ∈ l, v < r := by
  simp [memberLists, List.mem_flatMap, List.mem_listsOver]

/-- The member lists of the edges of hub networks: at most two vertex numbers below `n + h`, at
most one of them a hidden vertex (a number `≥ n`). -/
def hubMemberLists (n h : ℕ) : List (List ℕ) :=
  (memberLists (n + h) 2).filter fun l => decide ((l.filter fun v => decide (n ≤ v)).length ≤ 1)

/-- Membership in `hubMemberLists`. -/
theorem mem_hubMemberLists {l : List ℕ} :
    l ∈ hubMemberLists n h ↔
      (l.length ≤ 2 ∧ ∀ v ∈ l, v < n + h) ∧ (l.filter fun v => decide (n ≤ v)).length ≤ 1 := by
  simp [hubMemberLists, mem_memberLists]

section Primrec

variable {β : Type*} [Primcodable β]

/-- The lists of law vectors are primitive recursive. -/
theorem primrec_gridLawsOn {n h m G : β → ℕ} {C : β → List (List ℕ)} (hn : Primrec n)
    (hh : Primrec h) (hm : Primrec m) (hG : Primrec G) (hC : Primrec C) :
    Primrec fun b => gridLawsOn (n b) (h b) (m b) (G b) (C b) := by
  unfold gridLawsOn
  refine Primrec.list_flatMap (Primrec.list_listsOver.comp hC hm) ?_
  have hall : Primrec fun q : β × List (List ℕ) => (List.range (G q.1 + 2)).listsOver (m q.1) :=
    Primrec.list_listsOver.comp (Primrec.list_range.comp
      (Primrec.nat_add.comp (hG.comp Primrec.fst) (Primrec.const 2))) (hm.comp Primrec.fst)
  have hgrid : Primrec fun p : (β × List (List ℕ)) × List ℕ =>
      gridVec (n p.1.1) (h p.1.1) (m p.1.1) (G p.1.1) p.1.2 p.2 :=
    primrec_gridVec (hn.comp (Primrec.fst.comp Primrec.fst))
      (hh.comp (Primrec.fst.comp Primrec.fst)) (hm.comp (Primrec.fst.comp Primrec.fst))
      (hG.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact (Primrec.list_map hall hgrid.to₂).to₂

/-- The lists of member lists are primitive recursive. -/
theorem primrec_memberLists : Primrec₂ memberLists :=
  (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    (Primrec.list_listsOver.comp (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd).to₂)

/-- The member lists of hub edges are primitive recursive. -/
theorem primrec_hubMemberLists : Primrec₂ hubMemberLists := by
  have hfilt : Primrec₂ fun (L : List ℕ) (k : ℕ) => L.filter fun v => decide (k ≤ v) :=
    PrimrecRel.listFilter (R := fun v k : ℕ => k ≤ v) (Primrec.nat_le.comp Primrec.snd Primrec.fst)
  have hpred : PrimrecRel fun (l : List ℕ) (p : ℕ × ℕ) =>
      (l.filter fun v => decide (p.1 ≤ v)).length ≤ 1 :=
    Primrec.nat_le.comp
      (Primrec.list_length.comp (hfilt.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.const 1)
  have hL : Primrec fun p : ℕ × ℕ => memberLists (p.1 + p.2) 2 :=
    primrec_memberLists.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const 2)
  exact (PrimrecRel.listFilter hpred).comp hL Primrec.id
end Primrec

end NetCode

open NetCode

/-! ### The lists of rational laws -/

/-- The rational laws, read through `partitionCode`, of the networks on `Fin n ⊕ Fin h` with `m`
hyperedges of at most `k` members, at all biases that are multiples of `1 / (G + 1)`. The
argument is `(n, k, h, m, G)`. -/
def gridLaws (x : ℕ × ℕ × ℕ × ℕ × ℕ) : List (RatVec ℕ) :=
  gridLawsOn x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (memberLists (x.1 + x.2.2.1) x.2.1)

/-- The lists of rational laws are primitive recursive. -/
theorem primrec_gridLaws : Primrec gridLaws :=
  primrec_gridLawsOn Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (primrec_memberLists.comp (Primrec.nat_add.comp Primrec.fst
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (Primrec.fst.comp Primrec.snd))

variable {n k h m G : ℕ}

/-- Member lists of at most `k` numbers below `n + h` are numbers of vertices. -/
private theorem lt_of_mem_memberLists {l : List ℕ} (hl : l ∈ memberLists (n + h) k) :
    ∀ v ∈ l, v < n + h :=
  (mem_memberLists.1 hl).2

/-- Every vector of `gridLaws` is the law of a network with hyperedges of at most `k` members at
biases `a e / (G + 1)`. -/
theorem exists_network_of_mem_gridLaws {q : RatVec ℕ} (hq : q ∈ gridLaws (n, k, h, m, G)) :
    ∃ (N : Network (Fin n ⊕ Fin h) (Fin m)) (a : Fin m → ℕ),
      (∀ e, (N.members e).card ≤ k) ∧ (∀ e, a e ≤ G + 1) ∧
        q.onPartitions n = N.termLaw Sum.inl fun e => (a e : ℝ) / (G + 1) := by
  obtain ⟨M, a, hM, ha, hq⟩ := exists_of_mem_gridLawsOn (fun l hl => lt_of_mem_memberLists hl) hq
  exact ⟨_, a, fun e => (card_decode_le _).trans (mem_memberLists.1 (hM e)).1, ha, hq⟩

/-- The law of every network with hyperedges of at most `k` members at biases `a e / (G + 1)` is
listed by `gridLaws`. -/
theorem exists_mem_gridLaws (N : Network (Fin n ⊕ Fin h) (Fin m)) (a : Fin m → ℕ)
    (hN : ∀ e, (N.members e).card ≤ k) (ha : ∀ e, a e ≤ G + 1) :
    ∃ q ∈ gridLaws (n, k, h, m, G),
      q.onPartitions n = N.termLaw Sum.inl fun e => (a e : ℝ) / (G + 1) := by
  refine exists_mem_gridLawsOn (fun l hl => lt_of_mem_memberLists hl) N (fun e => ?_) a ha
  obtain ⟨S, hS, hlen, hlt, -⟩ := exists_decode_eq (N.members e)
  exact ⟨S, mem_memberLists.2 ⟨hlen ▸ hN e, hlt⟩, hS⟩

/-- Biases `a e / (G + 1)` with `a e ≤ G + 1` are biases. -/
theorem isBias_natCast_div {E : Type*} {G : ℕ} {a : E → ℕ} (ha : ∀ e, a e ≤ G + 1) :
    IsBias fun e => (a e : ℝ) / (G + 1) := fun e =>
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast ha e) (by positivity)⟩

/-- The vectors of `gridLaws (n, k, h, m, G)` are laws of networks with hyperedges of at most `k`
members. -/
theorem onPartitions_mem_rankLaws_of_mem_gridLaws {q : RatVec ℕ}
    (hq : q ∈ gridLaws (n, k, h, m, G)) : q.onPartitions n ∈ rankLaws (Fin n) k := by
  obtain ⟨N, a, hN, ha, hq⟩ := exists_network_of_mem_gridLaws hq
  exact ⟨_, _, N, _, hN, isBias_natCast_div ha, hq⟩

end Percolation
