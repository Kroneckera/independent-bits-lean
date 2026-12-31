/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Percolation.Lattice.LinePartition
public import Percolation.Undecidability.Decidable.NetworkValidity

/-!
# The line is decidable

Mark `n` points of the line `ℤ`, not necessarily different, and let `partitionLaw p a` be the law of
their partition into clusters for the bias `p` and the positions `a`.

* `Line.forall_partitionLaw_nonneg_iff`: a polynomial inequality in the masses holds for all biases
  and all positions if and only if it holds for the laws of all path networks with these terminals,
  with any probabilities of the edges. The reason is that the powers `1, p, p², …` come close to
  every number in `[0, 1]` when `p` tends to `1`.
* `lineValidityDecidable`: hence one algorithm receives `n` and an integer polynomial `Q` in the
  masses and decides whether `Q ≥ 0` holds for all biases `p ∈ [0, 1]` and all positions of the `n`
  points. The variables of `Q` are given by the codes of the partitions.

If the inequality may contain the bias `p` itself, then no such algorithm exists
(`lineValidityUndecidable`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions Percolation.Codes
open PosetLaws

namespace Percolation

open Percolation.Lattice NetCode

namespace Line

/-! ### Powers of a number near one -/

/-- The powers of `1 - δ` come within `δ` of every number in `[0, 1]`. -/
theorem exists_abs_pow_sub_le {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ g : ℕ, |(1 - δ) ^ g - t| ≤ δ := by
  have hex : ∃ g : ℕ, (1 - δ) ^ g < t + δ :=
    exists_pow_lt_of_lt_one (by linarith [ht.1]) (by linarith)
  classical
  refine ⟨Nat.find hex, abs_le.2 ⟨?_, by linarith [Nat.find_spec hex]⟩⟩
  rcases hg : Nat.find hex with _ | g
  · rw [pow_zero]
    linarith [ht.2]
  · have hmin : t + δ ≤ (1 - δ) ^ g := not_lt.1 (Nat.find_min hex (by omega))
    have : (1 - δ) * (t + δ) ≤ (1 - δ) ^ (g + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hmin (by linarith)
    nlinarith [mul_nonneg hδ.le (sub_nonneg.2 ht.2), mul_nonneg hδ.le (sub_nonneg.2 hδ1.le)]

variable {m : ℕ}

/-- **The line and the path networks.** A polynomial in the masses is nonnegative at the laws of
`m + 1` marked points of the line for all biases and all positions if and only if it is nonnegative
at the laws of all path networks on these terminals for all probabilities of the edges. -/
theorem forall_partitionLaw_nonneg_iff (Q : PolyList (Setoid (Fin (m + 1)))) :
    (∀ (p : unitInterval) (a : Fin (m + 1) → Site 1), 0 ≤ Q.eval (partitionLaw p a)) ↔
      ∀ (σ : Equiv.Perm (Fin (m + 1))) (t : Fin m → ℝ), IsBias t →
        0 ≤ Q.eval ((pathNetwork σ).termLaw id t) := by
  constructor
  · intro h σ t ht
    -- the vectors of powers `p ^ g k` are dense in the cube
    let D : Set (Fin m → ℝ) :=
      {u | ∃ (p : unitInterval) (g : Fin m → ℕ), u = fun k => (p : ℝ) ^ g k}
    have hD : t ∈ closure D := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      set δ := min (ε / 2) (1 / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
      choose g hg using fun k => exists_abs_pow_sub_le hδ hδ1 (ht k)
      refine ⟨_, ⟨⟨1 - δ, by linarith, by linarith⟩, g, rfl⟩, (dist_pi_lt_iff hε).2 fun k => ?_⟩
      rw [dist_comm, Real.dist_eq]
      exact ((hg k).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
    have hclosed : IsClosed {u : Fin m → ℝ | 0 ≤ Q.eval ((pathNetwork σ).termLaw id u)} :=
      isClosed_le continuous_const (Q.continuous_eval.comp ((pathNetwork σ).continuous_termLaw id))
    refine closure_minimal ?_ hclosed hD
    rintro _ ⟨p, g, rfl⟩
    -- marked points with the distances `g k` in the order `σ`
    let a : Fin (m + 1) → Site 1 := fun i _ => Fin.partialSum (fun k => (g k : ℤ)) (σ.symm i)
    have hstep (k : Fin m) : a (σ k.succ) 0 = a (σ k.castSucc) 0 + g k := by
      simp only [a, Equiv.symm_apply_apply]
      exact Fin.partialSum_succ _ k
    have hmono : Monotone fun k => a (σ k) 0 := Fin.monotone_iff_le_succ.2 fun k => by
      rw [hstep]
      omega
    have hlaw := partitionLaw_line p a hmono
    simp only [hstep, add_sub_cancel_left, Int.toNat_natCast] at hlaw
    rw [Set.mem_ofPred_eq, ← hlaw]
    exact h p a
  · intro h p a
    have hσ : Monotone fun k => a (Tuple.sort (fun i => a i 0) k) 0 :=
      Tuple.monotone_sort fun i => a i 0
    rw [partitionLaw_line p a hσ]
    exact h _ _ fun k => ⟨pow_nonneg (unitInterval.nonneg p) _,
      pow_le_one₀ (unitInterval.nonneg p) (unitInterval.le_one p)⟩

/-! ### The algorithm -/

/-- The member lists of the path network that visits the points of the list `L` in this order. -/
def pathMemberLists (L : List ℕ) : List (List ℕ) :=
  (List.range (L.length - 1)).map fun k => [L.getD k 0, L.getD (k + 1) 0]

/-- The member lists of a path network are primitive recursive in the order. -/
theorem primrec_pathMemberLists : Primrec pathMemberLists := by
  have hget {f : List ℕ × ℕ → ℕ} (hf : Primrec f) :
      Primrec fun x : List ℕ × ℕ => x.1.getD (f x) 0 :=
    (Primrec.list_getD 0).comp Primrec.fst hf
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.list_length
    (Primrec.const 1))) (Primrec.list_cons.comp (hget Primrec.snd) (Primrec.list_cons.comp
      (hget (Primrec.succ.comp Primrec.snd)) (Primrec.const []))).to₂

/-- The orders of the numbers `0, …, n - 1`: the lists of `n` numbers below `n` that contain all of
them. -/
def orders (n : ℕ) : List (List ℕ) :=
  ((List.range n).listsOver n).filter fun L => decide (∀ i < n, i ∈ L)

/-- `orders n` lists the permutations of the numbers `0, …, n - 1`. -/
theorem mem_orders {n : ℕ} {L : List ℕ} :
    L ∈ orders n ↔ ∃ σ : Equiv.Perm (Fin n), L = List.ofFn fun k => (σ k : ℕ) := by
  simp only [orders, List.mem_filter, List.mem_listsOver, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hlen, hlt⟩, hall⟩
    subst hlen
    let f : Fin L.length → Fin L.length := fun k => ⟨L[k], hlt _ (List.getElem_mem k.isLt)⟩
    have hf : f.Surjective := fun i => by
      obtain ⟨k, hk, hki⟩ := List.getElem_of_mem (hall i i.isLt)
      exact ⟨⟨k, hk⟩, Fin.ext hki⟩
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1
      (Finite.injective_iff_surjective.2 hf)), (List.ofFn_getElem (xs := L)).symm⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨⟨List.length_ofFn, fun v hv => ?_⟩, fun i hi => ?_⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
      exact (σ k).isLt
    · exact List.mem_ofFn.2 ⟨σ.symm ⟨i, hi⟩, by simp⟩

/-- The lists of orders are primitive recursive. -/
theorem primrec_orders : Primrec orders := by
  have hR : PrimrecRel fun (L : List ℕ) (n : ℕ) => ∀ i < n, i ∈ L :=
    PrimrecRel.forall_lt_comp (R := fun (x : List ℕ × ℕ) i => i ∈ x.1) Primrec.snd
      (PrimrecRel.list_mem.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
  exact hR.listFilter.comp (Primrec.list_listsOver.comp Primrec.list_range Primrec.id) Primrec.id

/-- The entries of the member lists of a path network are numbers of points. -/
theorem lt_of_mem_pathMemberLists {n : ℕ} {L : List ℕ} (hL : L ∈ orders n) :
    ∀ l ∈ pathMemberLists L, ∀ v ∈ l, v < n + 0 := by
  obtain ⟨σ, rfl⟩ := mem_orders.1 hL
  intro l hl v hv
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
  rw [List.mem_range] at hk
  have hget {i : ℕ} (hi : i < (List.ofFn fun k => (σ k : ℕ)).length) :
      (List.ofFn fun k => (σ k : ℕ)).getD i 0 < n := by
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
    exact Fin.isLt _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact hget (by omega)
  · exact hget (by omega)

/-- The laws of the path network of the order `σ` are the laws of the network that the algorithm
uses for the list of the values of `σ`. -/
theorem termLaw_pathMemberLists (σ : Equiv.Perm (Fin (m + 1))) {L : List ℕ}
    (hL : L = List.ofFn fun k => (σ k : ℕ)) (hm : m = (pathMemberLists L).length)
    (t : Fin (pathMemberLists L).length → ℝ) :
    (ofMemberLists (m + 1) 0 _ (pathMemberLists L)).termLaw Sum.inl t =
      (pathNetwork σ).termLaw id (t ∘ finCongr hm) := by
  classical
  have hlen : L.length = m + 1 := by rw [hL, List.length_ofFn]
  have hentry {i : ℕ} (hi : i < m + 1) : L.getD i 0 = σ ⟨i, hi⟩ := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp only [hL, List.getElem_ofFn]
  have hmem (k : Fin m) : (pathMemberLists L).getD k [] =
      [(σ k.castSucc : ℕ), (σ k.succ : ℕ)] := by
    rw [List.getD_eq_getElem _ _ (hm ▸ k.isLt)]
    simp only [pathMemberLists, List.getElem_map, List.getElem_range]
    rw [hentry (by omega), hentry (by omega)]
    rfl
  have hnet : (ofMemberLists (m + 1) 0 _ (pathMemberLists L)).comp (finCongr hm) =
      (pathNetwork σ).map (Sum.inl : Fin (m + 1) → Fin (m + 1) ⊕ Fin 0) := by
    ext k v
    rcases v with i | i
    · simp only [Network.members_comp, ofMemberLists_members, finCongr_apply, Fin.val_cast, hmem,
        mem_decode, finSumFinEquiv_apply_left, Fin.val_castAdd, Network.members_map,
        members_pathNetwork, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, exists_eq_right, Fin.val_inj]
    · exact i.elim0
  rw [← Network.termLaw_comp _ (finCongr hm), hnet, ← (pathNetwork σ).termLaw_map
    (Sum.inl_injective (α := Fin (m + 1)) (β := Fin 0))]
  rfl

end Line

open Line

/-- **The line is decidable.** One algorithm receives the number `n` of marked points and an integer
polynomial `Q` in the masses of the partitions of these points, whose variables are given by the
codes of the partitions, and decides whether `Q ≥ 0` holds at the laws of `n` marked points of the
line for all biases `p ∈ [0, 1]` and all positions of the points. -/
theorem lineValidityDecidable : ∃ d : ℕ × PolyList ℕ → Prop, ComputablePred d ∧
    ∀ (n : ℕ) (Q : PolyList (Setoid (Fin n))), d (n, Q.relabel partitionCode) ↔
      ∀ (p : unitInterval) (a : Fin n → Site 1), 0 ≤ Q.eval (partitionLaw p a) := by
  -- the condition: `Q` is nonnegative at the laws of the path networks of all orders
  let bad : ℕ × PolyList ℕ → List ℕ → Prop := fun x L =>
    ¬∀ t : Fin (pathMemberLists L).length → ℝ, IsBias t →
      0 ≤ x.2.eval (tableLaw _ (codeTable x.1 0 (pathMemberLists L)) t)
  have hbad : ComputablePred fun y : (ℕ × PolyList ℕ) × List ℕ => bad y.1 y.2 :=
    (ComputablePred.comp computablePred_forall_isBias_eval_nonneg
      (f := fun y : (ℕ × PolyList ℕ) × List ℕ => ((y.1.1, 0, pathMemberLists y.2), y.1.2))
      (((Primrec.fst.comp Primrec.fst).pair ((Primrec.const 0).pair
        (primrec_pathMemberLists.comp Primrec.snd))).pair (Primrec.snd.comp
          Primrec.fst)).to_comp).not
  refine ⟨fun x => ¬∃ L ∈ orders x.1, bad x L, (ComputablePred.exists_mem_list
    (primrec_orders.comp Primrec.fst).to_comp hbad).not, fun n Q => ?_⟩
  simp only [bad, not_exists, not_and, not_not]
  -- the laws in the algorithm are laws of partitions
  have hread : (∀ L ∈ orders n, ∀ t : Fin (pathMemberLists L).length → ℝ, IsBias t →
      0 ≤ (Q.relabel partitionCode).eval (tableLaw _ (codeTable n 0 (pathMemberLists L)) t)) ↔
      ∀ L ∈ orders n, ∀ t : Fin (pathMemberLists L).length → ℝ, IsBias t →
        0 ≤ Q.eval ((ofMemberLists n 0 _ (pathMemberLists L)).termLaw Sum.inl t) :=
    forall₂_congr fun L hL => forall_isBias_eval_relabel_nonneg_iff (lt_of_mem_pathMemberLists hL) Q
  refine hread.trans ?_
  rcases n with _ | m
  · -- without marked points there is one partition
    have h₁ {ν : Setoid (Fin 0) → ℝ} (hν : ∑ π, ν π = 1) : ν = fun _ => 1 := by
      have hsub : Subsingleton (Setoid (Fin 0)) := ⟨fun π π' => Setoid.ext fun i => i.elim0⟩
      funext π
      rw [← hν, Fintype.sum_subsingleton _ π]
    have h₂ (p : unitInterval) (a : Fin 0 → Site 1) : ∑ π, partitionLaw p a π = 1 := by
      rw [← lawProb_univ, lawProb_partitionLaw]
      simp
    have h₃ : [] ∈ orders 0 := mem_orders.2 ⟨1, by simp⟩
    constructor
    · intro H p a
      have := H [] h₃ (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩
      rw [h₁ (Network.sum_termLaw_eq_one _ _ _)] at this
      rwa [h₁ (h₂ p a)]
    · intro H L _ t _
      have := H 0 fun i => i.elim0
      rw [h₁ (h₂ _ _)] at this
      rwa [h₁ (Network.sum_termLaw_eq_one _ _ _)]
  · rw [forall_partitionLaw_nonneg_iff]
    have hlen (σ : Equiv.Perm (Fin (m + 1))) :
        m = (pathMemberLists (List.ofFn fun k => (σ k : ℕ))).length := by simp [pathMemberLists]
    constructor
    · intro H σ t ht
      have h := H _ (mem_orders.2 ⟨σ, rfl⟩) (t ∘ (finCongr (hlen σ)).symm) fun k => ht _
      rw [termLaw_pathMemberLists σ rfl (hlen σ)] at h
      simpa [Function.comp_def] using h
    · intro H L hL t ht
      obtain ⟨σ, rfl⟩ := mem_orders.1 hL
      rw [termLaw_pathMemberLists σ rfl (hlen σ)]
      exact H σ _ fun k => ht _

end Percolation
