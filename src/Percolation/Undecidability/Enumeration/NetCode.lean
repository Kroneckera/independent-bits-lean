/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Int
public import ComputableAnalysis.Computability.Primrec.List
public import ComputableAnalysis.Computability.Primrec.Nat
public import PosetLaws.Undecidability.Compactness.FairReadings
public import Percolation.Network.Executable
public import Percolation.Tools.Algebra.BigOperators
public import Percolation.Undecidability.Codes

/-!
# Rational laws of small networks, computably

Outline: `GUIDE.md` §10.1. Catalog: `docs/06-law-spaces-computability-and-undecidability.md`,
§6.3.

A network on `Fin n ⊕ Fin h` with the hyperedges `Fin m` is given as data by a list `M` of member
lists of vertex numbers, the terminals `0, …, n - 1` first and the hidden vertices
`n, …, n + h - 1` after them (`NetCode.ofMemberLists`). A configuration is a number `x < 2 ^ m`
whose bit `e` opens the hyperedge `e`, and the biases are multiples `a e / (G + 1)`.

* `NetCode.reach`: the vertex numbers found from a terminal by `n + h` rounds of exploration
  through open hyperedges. After decoding, a round of exploration is a round of `Network.step`
  (`NetCode.decode_reachStep`), so the vertices found form the cluster
  (`Network.clusterExec_eq_cluster`), and `NetCode.configCode` computes the code of the partition
  of the terminals (`NetCode.configCode_eq`).
* `NetCode.gridVec`: the law of the partition of the terminals as a rational vector on `ℕ`, the
  integer weight `∏ₑ (a e or G + 1 - a e)` of each configuration at the code of its partition,
  over the denominator `(G + 1) ^ m` (`NetCode.onPartitions_gridVec`). It is primitive recursive
  (`NetCode.primrec_gridVec`).

The lists of these vectors over all small networks are in
`Percolation/Undecidability/Enumeration/GridLaws.lean`.
-/

@[expose] public section

open BernoulliCube Finset
open PosetLaws.Undecidability (RatVec Cube)
open scoped Percolation.Partitions Percolation.Codes

namespace Percolation

namespace NetCode

/-! ### Numbered vertices and networks -/

variable {n h m : ℕ}

/-- The vertex of `Fin n ⊕ Fin h` with the number `x`, if `x < n + h`: the terminal `x` if
`x < n`, the hidden vertex `x - n` otherwise. -/
def vertexDecode (n h x : ℕ) : Option (Fin n ⊕ Fin h) :=
  if hx : x < n + h then some (finSumFinEquiv.symm ⟨x, hx⟩) else none

/-- The number `x` decodes to the vertex `v` iff it is the number of `v`. -/
theorem vertexDecode_eq_some_iff {x : ℕ} {v : Fin n ⊕ Fin h} :
    vertexDecode n h x = some v ↔ x = finSumFinEquiv v := by
  unfold vertexDecode
  split_ifs with hx
  · simp only [Option.some_inj, Equiv.symm_apply_eq, Fin.ext_iff]
  · simp only [false_iff]
    intro h
    exact hx (h ▸ (finSumFinEquiv v).isLt)

/-- The vertices with the numbers in a list; numbers `≥ n + h` are ignored. -/
def decode (n h : ℕ) (S : List ℕ) : Finset (Fin n ⊕ Fin h) :=
  (S.filterMap (vertexDecode n h)).toFinset

/-- A vertex belongs to the decoded list iff its number belongs to the list. -/
@[simp]
theorem mem_decode {S : List ℕ} {v : Fin n ⊕ Fin h} :
    v ∈ decode n h S ↔ (finSumFinEquiv v : ℕ) ∈ S := by
  simp [decode, List.mem_filterMap, vertexDecode_eq_some_iff]

/-- A decoded list has at most as many vertices as the list has entries. -/
theorem card_decode_le (S : List ℕ) : (decode n h S).card ≤ S.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

/-- The vertex of the number `finSumFinEquiv v` is at least `n` iff the vertex is hidden. -/
private theorem decide_le_finSumFinEquiv (v : Fin n ⊕ Fin h) :
    decide (n ≤ (finSumFinEquiv v : ℕ)) = v.isRight := by
  cases v with
  | inl a =>
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Sum.isRight_inl]
    exact decide_eq_false (not_le.2 a.isLt)
  | inr b =>
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Sum.isRight_inr]
    exact decide_eq_true (Nat.le_add_right _ _)

/-- The number of elements of a list satisfying a Boolean predicate is the cardinality of the
filtered finite set of its elements. -/
private theorem length_filter_toList {α : Type*} (s : Finset α) (p : α → Bool) :
    (s.toList.filter p).length = (s.filter fun a => p a).card := by
  rw [Finset.card_def, Finset.filter_val, ← Finset.coe_toList s, Multiset.filter_coe,
    Multiset.coe_card]
  simp

/-- The hidden vertices of a decoded list are at most as many as its entries `≥ n`. -/
theorem card_filter_isRight_decode_le (S : List ℕ) :
    ((decode n h S).filter fun v => v.isRight).card ≤
      (S.filter fun v => decide (n ≤ v)).length := by
  have key : (decode n h S).filter (fun v => v.isRight) =
      decode n h (S.filter fun v => decide (n ≤ v)) := by
    ext v
    simp only [Finset.mem_filter, mem_decode, List.mem_filter, decide_le_finSumFinEquiv]
  rw [key]
  exact card_decode_le _

/-- Every finite set of vertices is decoded from a list of at most `card` numbers below `n + h`,
of which as many are `≥ n` as the set has hidden vertices. -/
theorem exists_decode_eq (s : Finset (Fin n ⊕ Fin h)) :
    ∃ S : List ℕ, decode n h S = s ∧ S.length = s.card ∧ (∀ v ∈ S, v < n + h) ∧
      (S.filter fun v => decide (n ≤ v)).length = (s.filter fun v => v.isRight).card := by
  refine ⟨s.toList.map fun v => (finSumFinEquiv v : ℕ), ?_, ?_, ?_, ?_⟩
  · ext v
    rw [mem_decode, List.mem_map]
    constructor
    · rintro ⟨a, ha, hav⟩
      obtain rfl : a = v := finSumFinEquiv.injective (Fin.ext hav)
      exact Finset.mem_toList.1 ha
    · intro hv
      exact ⟨v, Finset.mem_toList.2 hv, rfl⟩
  · rw [List.length_map, Finset.length_toList]
  · intro v hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
    exact (finSumFinEquiv a).isLt
  · rw [List.filter_map, List.length_map]
    simp only [Function.comp_def, decide_le_finSumFinEquiv]
    exact length_filter_toList s _

/-- The network on `Fin n ⊕ Fin h` with the hyperedges `Fin m` whose hyperedge `e` has the
vertices with the numbers in the `e`-th list of `M`. -/
def ofMemberLists (n h m : ℕ) (M : List (List ℕ)) : Network (Fin n ⊕ Fin h) (Fin m) where
  members e := decode n h (M.getD e [])

/-- The members of a hyperedge of `ofMemberLists`. -/
@[simp]
theorem ofMemberLists_members (M : List (List ℕ)) (e : Fin m) :
    (ofMemberLists n h m M).members e = decode n h (M.getD e []) :=
  rfl

/-! ### Exploration -/

/-- The configuration with the number `x`: the hyperedge `e` is open iff bit `e` of `x` is set. -/
def config (m x : ℕ) (e : Fin m) : Bool :=
  x.testBit e

/-- The configuration of the binary number of a point of the cube is the point. -/
@[simp]
theorem config_equivFin (ω : Cube m) : config m (Cube.equivFin m ω) = ω :=
  funext fun e => Cube.testBit_equivFin ω e

/-- One round of exploration on vertex numbers: append to `S` the members of the hyperedges
`e < m` that are open in the configuration `x` and meet `S`. -/
def reachStep (m : ℕ) (M : List (List ℕ)) (x : ℕ) (S : List ℕ) : List ℕ :=
  S ++ (List.range m).flatMap fun e =>
    bif x.testBit e && (M.getD e []).any fun v => decide (v ∈ S) then M.getD e [] else []

/-- The vertex numbers found from `i` by `r` rounds of exploration. -/
def reach (r m : ℕ) (M : List (List ℕ)) (x i : ℕ) : List ℕ :=
  (reachStep m M x)^[r] [i]

/-- The member numbers of a hyperedge list are numbers of vertices. -/
private theorem lt_of_mem_getD {M : List (List ℕ)} (hM : ∀ l ∈ M, ∀ v ∈ l, v < n + h) (e : ℕ) :
    ∀ v ∈ M.getD e [], v < n + h := by
  intro v hv
  by_cases he : e < M.length
  · rw [List.getD_eq_getElem _ _ he] at hv
    exact hM _ (List.getElem_mem he) v hv
  · rw [List.getD_eq_default _ _ (by omega)] at hv
    simp at hv

/-- A hyperedge list meets a decoded list iff some of its numbers lies in the list. -/
private theorem not_disjoint_decode_iff {M : List (List ℕ)}
    (hM : ∀ l ∈ M, ∀ v ∈ l, v < n + h) (e : ℕ) (S : List ℕ) :
    ¬Disjoint (decode n h (M.getD e [])) (decode n h S) ↔
      ((M.getD e []).any fun v => decide (v ∈ S)) = true := by
  rw [Finset.not_disjoint_iff, List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hw'⟩
    simp only [mem_decode] at hw hw'
    exact ⟨_, hw, decide_eq_true hw'⟩
  · rintro ⟨u, hu, hu'⟩
    refine ⟨finSumFinEquiv.symm ⟨u, lt_of_mem_getD hM e u hu⟩, ?_, ?_⟩
    · simp only [mem_decode, Equiv.apply_symm_apply]
      exact hu
    · simp only [mem_decode, Equiv.apply_symm_apply]
      exact of_decide_eq_true hu'

/-- A number lies in a list chosen by a Boolean switch iff the switch is on and the number lies in
the list. -/
private theorem mem_cond_nil_iff (c : Bool) (L : List ℕ) (b : ℕ) :
    b ∈ (bif c then L else []) ↔ c = true ∧ b ∈ L := by
  cases c <;> simp

/-- A round of exploration is a round of `Network.step` after decoding. -/
theorem decode_reachStep {M : List (List ℕ)} (hM : ∀ l ∈ M, ∀ v ∈ l, v < n + h) (x : ℕ)
    (S : List ℕ) :
    decode n h (reachStep m M x S) = (ofMemberLists n h m M).step (config m x) (decode n h S) := by
  ext v
  simp only [mem_decode, Network.mem_step, ofMemberLists_members, reachStep, List.mem_append,
    List.mem_flatMap, List.mem_range, config, not_disjoint_decode_iff hM, mem_cond_nil_iff,
    Bool.and_eq_true]
  refine or_congr Iff.rfl ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩, fun ⟨e, h⟩ => ⟨e, e.isLt, h⟩⟩

/-- After decoding, `n + h` rounds of exploration from a terminal give its executable cluster. -/
theorem decode_reach {M : List (List ℕ)} (hM : ∀ l ∈ M, ∀ v ∈ l, v < n + h) (x : ℕ) (i : Fin n) :
    decode n h (reach (n + h) m M x i) =
      (ofMemberLists n h m M).clusterExec (config m x) {Sum.inl i} := by
  have key : ∀ r : ℕ, decode n h ((reachStep m M x)^[r] [(i : ℕ)]) =
      ((ofMemberLists n h m M).step (config m x))^[r] {Sum.inl i} := by
    intro r
    induction r with
    | zero =>
      ext v
      simp only [Function.iterate_zero, id, mem_decode, List.mem_singleton, Finset.mem_singleton]
      constructor
      · intro hv
        apply finSumFinEquiv.injective
        exact Fin.ext (by simpa using hv)
      · rintro rfl
        simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', decode_reachStep hM, ih]
  unfold reach
  rw [key (n + h), Network.clusterExec]
  simp only [Fintype.card_sum, Fintype.card_fin]

/-- Exploration from the terminal `i` finds the terminal `j` iff they lie in one open cluster. -/
theorem mem_reach_iff {M : List (List ℕ)} (hM : ∀ l ∈ M, ∀ v ∈ l, v < n + h) (x : ℕ)
    (i j : Fin n) :
    (j : ℕ) ∈ reach (n + h) m M x i ↔
      (ofMemberLists n h m M).conn (config m x) (Sum.inl i) (Sum.inl j) := by
  have hj : ((finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin h) : Fin (n + h)) : ℕ) = j := by simp
  rw [← hj, ← mem_decode, decode_reach hM, Network.clusterExec_eq_cluster, Network.mem_cluster]
  simp

/-! ### Codes and weights of configurations -/

/-- The code of the partition of the terminals in the configuration `x`. -/
def configCode (n h m : ℕ) (M : List (List ℕ)) (x : ℕ) : ℕ :=
  ((List.range n).map fun i => ((List.range n).map fun j =>
    if j ∈ reach (n + h) m M x i then 2 ^ (n * i + j) else 0).sum).sum

/-- `configCode` computes the code of the partition of the terminals. -/
theorem configCode_eq {M : List (List ℕ)} (hM : ∀ l ∈ M, ∀ v ∈ l, v < n + h) (x : ℕ) :
    configCode n h m M x =
      partitionCode ((ofMemberLists n h m M).termPartition Sum.inl (config m x)) := by
  unfold configCode partitionCode
  simp only [List.sum_map_range, ← Fin.sum_univ_eq_sum_range, mem_reach_iff hM x,
    Network.termPartition_apply]

/-- The integer weight `∏ₑ (A e or G + 1 - A e)` of the configuration `x`, for the numerators
`A`: the hyperedge `e` contributes `A e` if it is open and `G + 1 - A e` if it is closed. -/
def configWeight (m G : ℕ) (A : List ℕ) (x : ℕ) : ℤ :=
  ((List.range m).map fun e =>
    bif x.testBit e then (A.getD e 0 : ℤ) else (G : ℤ) + 1 - A.getD e 0).prod

/-- Divided by `(G + 1) ^ m`, the weight of a configuration is its probability at the biases
`A e / (G + 1)`. -/
theorem configWeight_div (m G : ℕ) (A : List ℕ) (ω : Cube m) :
    (configWeight m G A (Cube.equivFin m ω) : ℝ) / ((G : ℝ) + 1) ^ m =
      bernWeight (fun e : Fin m => (A.getD e 0 : ℝ) / (G + 1)) ω := by
  have hG : ((G : ℝ) + 1) ≠ 0 := by positivity
  unfold configWeight
  rw [List.prod_map_range, ← Fin.prod_univ_eq_prod_range (fun e => bif
    (Cube.equivFin m ω : ℕ).testBit e then (A.getD e 0 : ℤ) else (G : ℤ) + 1 - A.getD e 0)]
  simp only [Cube.testBit_equivFin, Bool.cond_eq_ite]
  have hpow : ((G : ℝ) + 1) ^ m = ∏ _e : Fin m, ((G : ℝ) + 1) := by
    simp [Finset.prod_const]
  rw [Int.cast_prod, hpow, ← Finset.prod_div_distrib]
  unfold bernWeight
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> push_cast <;> field_simp

/-! ### Laws as rational vectors -/

/-- The law of the partition of the terminals of `ofMemberLists n h m M` at the biases
`A e / (G + 1)`, as a rational vector on `ℕ`: the weight of each configuration at the code of its
partition, over the denominator `(G + 1) ^ m`. -/
def gridVec (n h m G : ℕ) (M : List (List ℕ)) (A : List ℕ) : RatVec ℕ :=
  ((List.range (2 ^ m)).map fun x => (configCode n h m M x, configWeight m G A x), (G + 1) ^ m)

/-- The sum of the weights of the entries of the first `N` numbers with the code `c`. -/
private theorem sum_filter_map_range (N c : ℕ) (u : ℕ → ℕ) (w : ℕ → ℤ) :
    ((((List.range N).map fun x => (u x, w x)).filter fun t => decide (t.1 = c)).map
      fun t => (t.2 : ℝ)).sum =
      ∑ x ∈ Finset.range N, if u x = c then (w x : ℝ) else 0 := by
  rw [← List.sum_map_range, List.sum_map_ite, List.filter_map, List.map_map]
  simp [Function.comp_def]

/-- The value of `gridVec` at `c`: the weights of the configurations with the code `c`, over
`(G + 1) ^ m`. -/
theorem toFun_gridVec (G : ℕ) (M : List (List ℕ)) (A : List ℕ) (c : ℕ) :
    (gridVec n h m G M A).toFun c =
      (∑ ω : Cube m, if configCode n h m M (Cube.equivFin m ω) = c then
        (configWeight m G A (Cube.equivFin m ω) : ℝ) else 0) / ((G : ℝ) + 1) ^ m := by
  have hsum := sum_filter_map_range (2 ^ m) c (fun x => configCode n h m M x)
    (fun x => configWeight m G A x)
  unfold RatVec.toFun gridVec
  push_cast
  rw [hsum, Finset.sum_range]
  congr 1
  exact (Equiv.sum_comp (Cube.equivFin m) (fun i : Fin (2 ^ m) =>
    if configCode n h m M i = c then (configWeight m G A i : ℝ) else 0)).symm

/-- **The vector `gridVec` is the law of the network**, read through `partitionCode`. -/
theorem onPartitions_gridVec {M : List (List ℕ)} (hM : ∀ l ∈ M, ∀ v ∈ l, v < n + h) (G : ℕ)
    (A : List ℕ) :
    (gridVec n h m G M A).onPartitions n =
      (ofMemberLists n h m M).termLaw Sum.inl fun e => (A.getD e 0 : ℝ) / (G + 1) := by
  funext π
  rw [RatVec.onPartitions_apply, toFun_gridVec, Network.termLaw_apply, bernProb_def, bernExp,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [configCode_eq hM, config_equivFin, partitionCode_inj]
  rw [← configWeight_div]
  by_cases hω : (ofMemberLists n h m M).termPartition Sum.inl ω = π
  · simp [hω]
  · simp [hω]

/-! ### Primitive recursion -/

section Primrec

variable {β : Type*} [Primcodable β]

/-- A round of exploration is primitive recursive. -/
theorem primrec_reachStep {m : β → ℕ} {M : β → List (List ℕ)} {x : β → ℕ} {S : β → List ℕ}
    (hm : Primrec m) (hM : Primrec M) (hx : Primrec x) (hS : Primrec S) :
    Primrec fun b => reachStep (m b) (M b) (x b) (S b) := by
  have hmem : Primrec₂ fun (q : β × ℕ) (v : ℕ) => decide (v ∈ S q.1) :=
    (PrimrecRel.list_mem.comp Primrec.snd (hS.comp (Primrec.fst.comp Primrec.fst))).decide
  have hany : Primrec fun q : β × ℕ => ((M q.1).getD q.2 []).any fun v => decide (v ∈ S q.1) :=
    Primrec.list_any ((Primrec.list_getD ([] : List ℕ)).comp (hM.comp Primrec.fst) Primrec.snd)
      hmem
  have hcond : Primrec fun q : β × ℕ =>
      (x q.1).testBit q.2 && ((M q.1).getD q.2 []).any fun v => decide (v ∈ S q.1) :=
    Primrec.and.comp
      (Primrec.nat_testBit.comp (hx.comp Primrec.fst) Primrec.snd) hany
  have hthen : Primrec fun q : β × ℕ => (M q.1).getD q.2 [] :=
    (Primrec.list_getD ([] : List ℕ)).comp (hM.comp Primrec.fst) Primrec.snd
  have hG : Primrec₂ fun (b : β) (e : ℕ) => bif (x b).testBit e &&
      ((M b).getD e []).any (fun v => decide (v ∈ S b)) then (M b).getD e [] else [] :=
    Primrec.cond hcond hthen (Primrec.const [])
  exact (Primrec.list_append.comp hS (Primrec.list_flatMap (Primrec.list_range.comp hm) hG)).of_eq
    fun b => rfl

/-- Exploration is primitive recursive. -/
theorem primrec_reach {r m : β → ℕ} {M : β → List (List ℕ)} {x i : β → ℕ} (hr : Primrec r)
    (hm : Primrec m) (hM : Primrec M) (hx : Primrec x) (hi : Primrec i) :
    Primrec fun b => reach (r b) (m b) (M b) (x b) (i b) :=
  Primrec.nat_iterate hr (Primrec.list_cons.comp hi (Primrec.const []))
    (primrec_reachStep (hm.comp Primrec.fst) (hM.comp Primrec.fst) (hx.comp Primrec.fst)
      Primrec.snd)

/-- The code of a configuration is primitive recursive. -/
theorem primrec_configCode {n h m : β → ℕ} {M : β → List (List ℕ)} {x : β → ℕ}
    (hn : Primrec n) (hh : Primrec h) (hm : Primrec m) (hM : Primrec M) (hx : Primrec x) :
    Primrec fun b => configCode (n b) (h b) (m b) (M b) (x b) := by
  have hr : Primrec fun q : β × ℕ => n q.1 + h q.1 :=
    Primrec.nat_add.comp (hn.comp Primrec.fst) (hh.comp Primrec.fst)
  have hR : Primrec fun q : β × ℕ => reach (n q.1 + h q.1) (m q.1) (M q.1) (x q.1) q.2 :=
    primrec_reach hr (hm.comp Primrec.fst) (hM.comp Primrec.fst) (hx.comp Primrec.fst)
      Primrec.snd
  have hc : PrimrecPred fun w : (β × ℕ) × ℕ =>
      w.2 ∈ reach (n w.1.1 + h w.1.1) (m w.1.1) (M w.1.1) (x w.1.1) w.1.2 :=
    PrimrecRel.list_mem.comp Primrec.snd (hR.comp Primrec.fst)
  have hf : Primrec fun w : (β × ℕ) × ℕ => 2 ^ (n w.1.1 * w.1.2 + w.2) :=
    Primrec.nat_pow.comp (Primrec.const 2)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (hn.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hJ : Primrec₂ fun (q : β × ℕ) (j : ℕ) =>
      if j ∈ reach (n q.1 + h q.1) (m q.1) (M q.1) (x q.1) q.2 then
        2 ^ (n q.1 * q.2 + j) else 0 :=
    Primrec.ite hc hf (Primrec.const 0)
  have hI : Primrec₂ fun (b : β) (i : ℕ) => ((List.range (n b)).map fun j =>
      if j ∈ reach (n b + h b) (m b) (M b) (x b) i then 2 ^ (n b * i + j) else 0).sum :=
    Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp (hn.comp Primrec.fst)) hJ)
  exact (Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp hn) hI)).of_eq fun b => rfl

/-- The weight of a configuration is primitive recursive. -/
theorem primrec_configWeight {m G : β → ℕ} {A : β → List ℕ} {x : β → ℕ} (hm : Primrec m)
    (hG : Primrec G) (hA : Primrec A) (hx : Primrec x) :
    Primrec fun b => configWeight (m b) (G b) (A b) (x b) := by
  have hAe : Primrec fun q : β × ℕ => (A q.1).getD q.2 0 :=
    (Primrec.list_getD (0 : ℕ)).comp (hA.comp Primrec.fst) Primrec.snd
  have hc : Primrec fun q : β × ℕ => (x q.1).testBit q.2 :=
    Primrec.nat_testBit.comp (hx.comp Primrec.fst) Primrec.snd
  have hf : Primrec fun q : β × ℕ => ((A q.1).getD q.2 0 : ℤ) :=
    Primrec.int_natCast.comp hAe
  have hg : Primrec fun q : β × ℕ => (G q.1 : ℤ) + 1 - ((A q.1).getD q.2 0 : ℤ) :=
    Primrec.int_sub.comp
      (Primrec.int_add.comp (Primrec.int_natCast.comp (hG.comp Primrec.fst)) (Primrec.const 1))
      (Primrec.int_natCast.comp hAe)
  have hW : Primrec₂ fun (b : β) (e : ℕ) => bif (x b).testBit e then
      ((A b).getD e 0 : ℤ) else (G b : ℤ) + 1 - ((A b).getD e 0 : ℤ) :=
    Primrec.cond hc hf hg
  exact (Primrec.int_list_prod.comp (Primrec.list_map (Primrec.list_range.comp hm) hW)).of_eq
    fun b => rfl

/-- The law vector of a network is primitive recursive. -/
theorem primrec_gridVec {n h m G : β → ℕ} {M : β → List (List ℕ)} {A : β → List ℕ}
    (hn : Primrec n) (hh : Primrec h) (hm : Primrec m) (hG : Primrec G) (hM : Primrec M)
    (hA : Primrec A) :
    Primrec fun b => gridVec (n b) (h b) (m b) (G b) (M b) (A b) := by
  unfold gridVec
  have hn' : Primrec fun q : β × ℕ => n q.1 := hn.comp Primrec.fst
  have hh' : Primrec fun q : β × ℕ => h q.1 := hh.comp Primrec.fst
  have hm' : Primrec fun q : β × ℕ => m q.1 := hm.comp Primrec.fst
  have hG' : Primrec fun q : β × ℕ => G q.1 := hG.comp Primrec.fst
  have hM' : Primrec fun q : β × ℕ => M q.1 := hM.comp Primrec.fst
  have hA' : Primrec fun q : β × ℕ => A q.1 := hA.comp Primrec.fst
  exact Primrec.pair
    (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2) hm))
      (Primrec.pair
        (primrec_configCode hn' hh' hm' hM' Primrec.snd)
        (primrec_configWeight hm' hG' hA' Primrec.snd)).to₂)
    (Primrec.nat_pow.comp (Primrec.succ.comp hG) hm)

end Primrec

end NetCode

end Percolation
