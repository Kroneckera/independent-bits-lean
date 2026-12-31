/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.Merge
public import Percolation.Undecidability.Decidable.TableValidity
public import Percolation.Undecidability.Enumeration.GridLaws

/-!
# Validity for a bounded number of hidden vertices is decidable

A network on `Fin n ⊕ Fin h` without probabilities is given by a list `M` of member lists of its
hyperedges, in which the terminals are the numbers `0, …, n - 1` and the hidden vertices are the
numbers `n, …, n + h - 1` (`NetCode.ofMemberLists`).

* `computablePred_forall_isBias_eval_nonneg`: one algorithm receives `n`, `h`, `M` and an integer
  polynomial `Q` in the masses of the partitions of the terminals, and decides whether `Q` is
  nonnegative at the laws of this network for all probabilities of the hyperedges.
* `computablePred_forall_card_hidden_le_eval_nonneg`: for hub networks, the bond networks without an
  edge between two hidden vertices, one algorithm receives `Q` and a number `h`, and decides whether
  `Q` is nonnegative at the laws of all hub networks with at most `h` hidden vertices. The number of
  edges is not bounded, but parallel edges can be merged.

The variable of a partition in `Q` is its code, or the partition itself for a fixed number of
terminals.
-/

@[expose] public section

open BernoulliCube Finset
open PosetLaws.Undecidability (Cube tableFun tableFun_tableOf)
open scoped Percolation.Partitions Percolation.Codes
open PosetLaws

namespace Percolation

namespace NetCode

/-- The table of the map that sends a configuration of the network with the member lists `M` to the
code of the partition of the terminals. -/
def codeTable (n h : ℕ) (M : List (List ℕ)) : List ℕ :=
  (List.range (2 ^ M.length)).map (configCode n h M.length M)

/-- The table is primitive recursive in the network. -/
theorem primrec_codeTable :
    Primrec fun x : ℕ × ℕ × List (List ℕ) => codeTable x.1 x.2.1 x.2.2 := by
  have hM : Primrec fun x : ℕ × ℕ × List (List ℕ) => x.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2)
    (Primrec.list_length.comp hM))) (primrec_configCode (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.list_length.comp
        (hM.comp Primrec.fst)) (hM.comp Primrec.fst) Primrec.snd).to₂

variable {n h : ℕ} {M : List (List ℕ)}

/-- The table law of the table of a network: a mass is the probability of a code. -/
theorem tableLaw_codeTable (hM : ∀ l ∈ M, ∀ v ∈ l, v < n + h) (p : Fin M.length → ℝ)
    (π : Setoid (Fin n)) : tableLaw M.length (codeTable n h M) p (partitionCode π) =
      (ofMemberLists n h M.length M).termLaw Sum.inl p π := by
  have hfun (ω : Cube M.length) : tableFun M.length (codeTable n h M) ω =
      partitionCode ((ofMemberLists n h M.length M).termPartition Sum.inl ω) := by
    rw [tableFun, codeTable, List.getI_eq_getElem _ (by simp), List.getElem_map,
      List.getElem_range, configCode_eq hM, config_equivFin]
  simp only [tableLaw, hfun, partitionCode_inj]
  rw [Network.termLaw_apply, bernProb_def, bernExp]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hω : (ofMemberLists n h M.length M).termPartition Sum.inl ω = π <;> simp [hω]

end NetCode

open NetCode

/-! ### One network -/

/-- **Validity on the laws of one network is decidable.** One algorithm receives the numbers `n` and
`h` of terminals and hidden vertices, the member lists `M` of the hyperedges and an integer
polynomial `Q` whose variables are codes of partitions. It decides whether `Q` is nonnegative at the
laws of the network for all probabilities of the hyperedges. -/
theorem computablePred_forall_isBias_eval_nonneg :
    ComputablePred fun x : (ℕ × ℕ × List (List ℕ)) × PolyList ℕ =>
      ∀ p : Fin x.1.2.2.length → ℝ, IsBias p →
        0 ≤ x.2.eval (tableLaw x.1.2.2.length (codeTable x.1.1 x.1.2.1 x.1.2.2) p) :=
  ComputablePred.comp computablePred_forall_nonneg_tableLaw
    (f := fun x : (ℕ × ℕ × List (List ℕ)) × PolyList ℕ =>
      ((x.1.2.2.length, codeTable x.1.1 x.1.2.1 x.1.2.2), x.2))
    (((Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
      (primrec_codeTable.comp Primrec.fst)).pair Primrec.snd).to_comp

/-- For a fixed number of terminals the condition of `computablePred_forall_isBias_eval_nonneg`
speaks about the laws of the network. -/
theorem forall_isBias_eval_relabel_nonneg_iff {n h : ℕ} {M : List (List ℕ)}
    (hM : ∀ l ∈ M, ∀ v ∈ l, v < n + h) (Q : PolyList (Setoid (Fin n))) :
    (∀ p : Fin M.length → ℝ, IsBias p →
      0 ≤ (Q.relabel partitionCode).eval (tableLaw M.length (codeTable n h M) p)) ↔
    ∀ p : Fin M.length → ℝ, IsBias p →
      0 ≤ Q.eval ((ofMemberLists n h M.length M).termLaw Sum.inl p) :=
  forall₂_congr fun p _ => by
    rw [PolyList.eval_relabel, show tableLaw M.length (codeTable n h M) p ∘ partitionCode =
      (ofMemberLists n h M.length M).termLaw Sum.inl p from funext (tableLaw_codeTable hM p)]

/-! ### Hub networks with a bounded number of hidden vertices -/

/-- The law of a hub network with at most `h` hidden vertices is a law of the network on
`Fin n ⊕ Fin h` that has one edge for every admissible set of vertices. -/
theorem exists_termLaw_hubMemberLists_eq {n h h' m : ℕ} (hh : h' ≤ h)
    {N : Network (Fin n ⊕ Fin h') (Fin m)} (hN : N.IsBond)
    (hN' : ∀ e, ((N.members e).filter fun v => v.isRight).card ≤ 1) {p : Fin m → ℝ}
    (hp : IsBias p) :
    ∃ q : Fin (hubMemberLists n h).length → ℝ, IsBias q ∧ N.termLaw Sum.inl p =
      (ofMemberLists n h (hubMemberLists n h).length (hubMemberLists n h)).termLaw Sum.inl q := by
  classical
  -- add hidden vertices without edges
  set g : Fin n ⊕ Fin h' → Fin n ⊕ Fin h := Sum.map id (Fin.castLE hh)
  have hg : g.Injective := Sum.map_injective.2 ⟨Function.injective_id, Fin.castLE_injective hh⟩
  -- the place of an edge in the list of all admissible sets
  have hidx (e : Fin m) : ∃ i : Fin (hubMemberLists n h).length, (N.map g).members e =
      (ofMemberLists n h (hubMemberLists n h).length (hubMemberLists n h)).members i := by
    obtain ⟨S, hS, hlen, hlt, hhid⟩ := exists_decode_eq ((N.map g).members e)
    have hmem : S ∈ hubMemberLists n h := by
      refine mem_hubMemberLists.2 ⟨⟨hlen ▸ Network.isBond_map hN g e, hlt⟩, hhid ▸ ?_⟩
      have hright (v : Fin n ⊕ Fin h') : (g v).isRight = v.isRight := by rcases v with v | v <;> rfl
      rw [Network.members_map, filter_image]
      simp only [hright]
      exact card_image_le.trans (hN' e)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, hi⟩, by simp [hS, hi]⟩
  choose f hf using hidx
  refine ⟨fun i => bernProb p {ω | ∃ e, f e = i ∧ ω e = true},
    fun i => ⟨bernProb_nonneg hp _, bernProb_le_one hp _⟩, ?_⟩
  rw [← Network.termLaw_eq_of_members_eq (N.map g) _ f hf Sum.inl p, ← N.termLaw_map hg Sum.inl p]
  rfl

/-- **Validity for a bounded number of hidden vertices is decidable.** For hub networks with `n`
terminals one algorithm receives an integer polynomial `Q` in the masses and a number `h`, and
decides whether `Q` is nonnegative at the laws of all hub networks with at most `h` hidden vertices
and any number of edges. -/
theorem computablePred_forall_card_hidden_le_eval_nonneg (n : ℕ) :
    ComputablePred fun x : PolyList (Setoid (Fin n)) × ℕ =>
      ∀ (h m : ℕ) (N : Network (Fin n ⊕ Fin h) (Fin m)) (p : Fin m → ℝ), h ≤ x.2 → N.IsBond →
        (∀ e, ((N.members e).filter fun v => v.isRight).card ≤ 1) → IsBias p →
          0 ≤ x.1.eval (N.termLaw Sum.inl p) := by
  have hprim : Primrec fun x : PolyList (Setoid (Fin n)) × ℕ =>
      ((n, x.2, hubMemberLists n x.2), x.1.relabel partitionCode) :=
    ((Primrec.const n).pair (Primrec.snd.pair (primrec_hubMemberLists.comp (Primrec.const n)
      Primrec.snd))).pair ((PolyList.primrec_relabel (Primrec.dom_finite _)).comp Primrec.fst)
  refine (ComputablePred.comp computablePred_forall_isBias_eval_nonneg
    hprim.to_comp).of_eq fun x => ?_
  have hM : ∀ l ∈ hubMemberLists n x.2, ∀ v ∈ l, v < n + x.2 := fun l hl =>
    (mem_hubMemberLists.1 hl).1.2
  refine (forall_isBias_eval_relabel_nonneg_iff hM x.1).trans ⟨?_, ?_⟩
  · intro H h m N p hh hN hN' hp
    obtain ⟨q, hq, hlaw⟩ := exists_termLaw_hubMemberLists_eq hh hN hN' hp
    exact hlaw ▸ H q hq
  · intro H p hp
    have hmem (e : Fin (hubMemberLists n x.2).length) :
        (hubMemberLists n x.2).getD e [] ∈ hubMemberLists n x.2 := by
      rw [List.getD_eq_getElem _ _ e.isLt]
      exact List.getElem_mem _
    exact H _ _ _ p le_rfl
      (fun e => (card_decode_le _).trans (mem_hubMemberLists.1 (hmem e)).1.1)
      (fun e => (card_filter_isRight_decode_le _).trans (mem_hubMemberLists.1 (hmem e)).2) hp

end Percolation
