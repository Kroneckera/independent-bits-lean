/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import ComputableAnalysis.Computability.Primrec.Int
public import Percolation.Law.TwoValues
public import Percolation.Undecidability.Decidable.TableValidity
public import Percolation.Undecidability.Syntax.PairLabels

/-!
# Affine pair inequalities on deterministic partitions

See `GUIDE.md` §10, pair inequalities. The readings use increasing pairs of natural
labels, padded by zero outside the terminal set.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws
open scoped Percolation.Partitions

namespace Percolation

/-- For a polynomial of degree at most `1`, `Q.eval (pairConn μ)` is the average over partitions
`π` of `Q.eval (pairConn (Pi.single π 1))`. -/
theorem eval_pairConn_eq_sum_of_degree_le_one {n : ℕ} {Q : PolyList (ℕ × ℕ)} (hQ : Q.degree ≤ 1)
    {μ : Setoid (Fin n) → ℝ} (hμ : ∑ π, μ π = 1) :
    Q.eval (pairConn μ) = ∑ π, μ π * Q.eval (pairConn (Pi.single π 1)) := by
  -- a pair value is the mean of its values at the point masses
  have hpair : ∀ e : ℕ × ℕ, pairConn μ e = ∑ π, μ π * pairConn (Pi.single π 1) e := by
    intro e
    by_cases h : e.1 < n ∧ e.2 < n
    · simp only [pairConn, h, true_and, ↓reduceDIte, connProb_def, lawProb_single]
      exact lawProb_eq_sum_mul _ _
    · simp [pairConn, h]
  induction Q with
  | nil => simp
  | cons t Q ih =>
    rw [PolyList.degree_cons, max_le_iff] at hQ
    obtain ⟨c, l⟩ := t
    simp only [PolyList.eval_cons, mul_add, Finset.sum_add_distrib, ← ih hQ.2]
    congr 1
    match l, hQ.1 with
    | [], _ => simp [← Finset.sum_mul, hμ]
    | [e], _ =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hpair e,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun π _ => by ring
    | _ :: _ :: _, h => simp at h

/-- **Affine pair validity on deterministic partitions.** For any class `K` between
`bondLaws (Fin n)` and `simplex (Setoid (Fin n))`, an affine pair polynomial is
nonnegative on `K` iff it is nonnegative on all deterministic partitions of `Fin n`. -/
theorem forall_nonneg_pairConn_iff_of_degree_le_one {n : ℕ} {K : Set (Setoid (Fin n) → ℝ)}
    (h₁ : bondLaws (Fin n) ⊆ K) (h₂ : K ⊆ simplex (Setoid (Fin n)))
    {Q : PolyList (ℕ × ℕ)} (hQ : Q.degree ≤ 1) :
    (∀ μ ∈ K, 0 ≤ Q.eval (pairConn μ)) ↔
      ∀ π : Setoid (Fin n), 0 ≤ Q.eval (pairConn (Pi.single π 1)) := by
  refine ⟨fun h π => h _ (h₁ (single_mem_rankLaws le_rfl π)), fun h μ hμ => ?_⟩
  rw [eval_pairConn_eq_sum_of_degree_le_one hQ (h₂ hμ).2]
  exact sum_nonneg fun π _ => mul_nonneg ((h₂ hμ).1 π) (h π)

/-- Colouring-list reading of a partition: `1` if `e.1, e.2 < n` and they receive the same colour in
`c`, and `0` otherwise. -/
def colourPairVal (n : ℕ) (c : List ℕ) (e : ℕ × ℕ) : ℤ :=
  if e.1 < n ∧ e.2 < n ∧ c.getD e.1 0 = c.getD e.2 0 then 1 else 0

/-- Every deterministic partition of `Fin n` is realized by a colouring list `c` of length `n` with
entries in `0, …, n - 1`. -/
theorem exists_colour_list_pairConn_eq (n : ℕ) (π : Setoid (Fin n)) :
    ∃ c ∈ (List.range n).listsOver n,
      ∀ e : ℕ × ℕ, (colourPairVal n c e : ℝ) = pairConn (Pi.single π 1) e := by
  classical
  -- the canonical element of the block of `i`
  let rep : Fin n → Fin n := fun i => (Quotient.mk π i).out
  have hrep : ∀ i j, rep i = rep j ↔ π i j := by
    intro i j
    constructor
    · intro h
      have h1 : Quotient.mk π (rep i) = Quotient.mk π i := Quotient.out_eq _
      have h2 : Quotient.mk π (rep j) = Quotient.mk π j := Quotient.out_eq _
      rw [h] at h1
      exact Quotient.exact (h1.symm.trans h2)
    · intro h
      exact congrArg Quotient.out (Quotient.sound h)
  refine ⟨(List.range n).map fun i => if h : i < n then (rep ⟨i, h⟩).val else 0, ?_, ?_⟩
  · refine List.mem_listsOver.2 ⟨by simp, fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have hi' : i < n := List.mem_range.1 hi
    simp only [hi', ↓reduceDIte]
    exact List.mem_range.2 (rep _).isLt
  · intro e
    unfold colourPairVal
    have hc : ∀ i (hi : i < n),
        ((List.range n).map fun i => if h : i < n then (rep ⟨i, h⟩).val else 0).getD i 0 =
          (rep ⟨i, hi⟩).val := by
      intro i hi
      simp [List.getD_eq_getElem?_getD, hi]
    by_cases h : e.1 < n ∧ e.2 < n
    · simp only [pairConn, h, true_and, ↓reduceDIte, hc e.1 h.1, hc e.2 h.2, Fin.val_inj, hrep,
        connProb_def, lawProb_single, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs <;> simp_all
    · split_ifs with h'
      · exact absurd ⟨h'.1, h'.2.1⟩ h
      · simp [pairConn, h]

/-- Conversely, every colouring list defines a deterministic partition with the same pair values. -/
theorem exists_setoid_pairConn_eq (n : ℕ) (c : List ℕ) :
    ∃ π : Setoid (Fin n),
      ∀ e : ℕ × ℕ, (colourPairVal n c e : ℝ) = pairConn (Pi.single π 1) e := by
  classical
  refine ⟨Setoid.ker fun i : Fin n => c.getD i 0, fun e => ?_⟩
  unfold colourPairVal pairConn
  by_cases h : e.1 < n ∧ e.2 < n
  · simp only [h, true_and, ↓reduceDIte, connProb_def, lawProb_single]
    rw [Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, Pi.one_apply, Setoid.ker_def]
    split_ifs <;> simp
  · simp only [h, ↓reduceDIte]
    split_ifs with hc
    · exact absurd ⟨hc.1, hc.2.1⟩ h
    · simp

/-- The colouring reading `colourPairVal` is primitive recursive in the colouring list and `n`. -/
private theorem primrec₂_colourPairVal :
    Primrec₂ fun (a : ℕ × List ℕ) (e : ℕ × ℕ) => colourPairVal a.1 a.2 e := by
  have hc : PrimrecPred fun y : (ℕ × List ℕ) × (ℕ × ℕ) =>
      y.2.1 < y.1.1 ∧ y.2.2 < y.1.1 ∧ y.1.2.getD y.2.1 0 = y.1.2.getD y.2.2 0 := by
    refine (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).and
      ((Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).and ?_)
    exact Primrec.eq.comp
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact Primrec.ite hc (Primrec.const 1) (Primrec.const 0)

/-- Evaluating an integer polynomial at an integer assignment `f a` that depends primitive
recursively on a parameter `a` is primitive recursive in `(a, Q)`. -/
private theorem primrec₂_eval_colour {α : Type*} [Primcodable α] {f : α → (ℕ × ℕ) → ℤ}
    (hf : Primrec₂ f) : Primrec₂ fun (a : α) (Q : PolyList (ℕ × ℕ)) => Q.eval (f a) := by
  have hterm : Primrec fun y : (α × PolyList (ℕ × ℕ)) × (ℤ × List (ℕ × ℕ)) =>
      y.2.1 * (y.2.2.map (f y.1.1)).prod := by
    have hmap : Primrec fun y : (α × PolyList (ℕ × ℕ)) × (ℤ × List (ℕ × ℕ)) =>
        y.2.2.map (f y.1.1) :=
      Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (hf.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂
    exact Primrec.int_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.int_list_prod.comp hmap)
  have hsum : Primrec fun x : α × PolyList (ℕ × ℕ) =>
      (x.2.map fun t => t.1 * (t.2.map (f x.1)).prod).sum :=
    Primrec.int_list_sum.comp (Primrec.list_map Primrec.snd hterm.to₂)
  exact hsum.to₂

/-- A polynomial is nonnegative at all colouring readings of the lists of
`(List.range n).listsOver n` iff it is nonnegative at all deterministic partitions. -/
private theorem forall_nonneg_pairConn_iff_colour {n : ℕ} {Q : PolyList (ℕ × ℕ)} :
    (∀ π : Setoid (Fin n), 0 ≤ Q.eval (pairConn (Pi.single π 1))) ↔
      ∀ c ∈ (List.range n).listsOver n, 0 ≤ Q.eval (colourPairVal n c) := by
  constructor
  · intro h c _
    obtain ⟨π, hπ⟩ := exists_setoid_pairConn_eq n c
    have key : ((Q.eval (colourPairVal n c) : ℤ) : ℝ) = Q.eval (pairConn (Pi.single π 1)) := by
      rw [← PosetLaws.PolyList.eval_intCast]
      exact congrArg (PolyList.eval Q) (funext hπ)
    have := h π
    rw [← key] at this
    exact_mod_cast this
  · intro h π
    obtain ⟨c, hc, hπ⟩ := exists_colour_list_pairConn_eq n π
    have key : ((Q.eval (colourPairVal n c) : ℤ) : ℝ) = Q.eval (pairConn (Pi.single π 1)) := by
      rw [← PosetLaws.PolyList.eval_intCast]
      exact congrArg (PolyList.eval Q) (funext hπ)
    rw [← key]
    exact_mod_cast h c hc

/-- **Uniform decidability of affine pair validity.** For any family `K` between `bondLaws` and
the probability simplex, validity of affine pair polynomials is uniformly decidable in
`(n, Q)`. -/
theorem computablePred_affine_pairValidity {K : (n : ℕ) → Set (Setoid (Fin n) → ℝ)}
    (h₁ : ∀ n, bondLaws (Fin n) ⊆ K n)
    (h₂ : ∀ n, K n ⊆ simplex (Setoid (Fin n))) :
    ComputablePred fun x : ℕ × PolyList (ℕ × ℕ) =>
      x.2.degree ≤ 1 ∧ ∀ μ ∈ K x.1, 0 ≤ x.2.eval (pairConn μ) := by
  have hL : Primrec fun x : ℕ × PolyList (ℕ × ℕ) => (List.range x.1).listsOver x.1 :=
    Primrec.list_listsOver.comp (Primrec.list_range.comp Primrec.fst) Primrec.fst
  have hdeg : PrimrecPred fun x : ℕ × PolyList (ℕ × ℕ) => x.2.degree ≤ 1 :=
    Primrec.nat_le.comp (PosetLaws.PolyList.primrec_degree.comp Primrec.snd) (Primrec.const 1)
  have heval : Primrec fun p : List ℕ × (ℕ × PolyList (ℕ × ℕ)) =>
      p.2.2.eval (colourPairVal p.2.1 p.1) :=
    (primrec₂_eval_colour primrec₂_colourPairVal).comp
      (Primrec.pair (Primrec.fst.comp Primrec.snd) Primrec.fst) (Primrec.snd.comp Primrec.snd)
  have hR : PrimrecRel fun (c : List ℕ) (x : ℕ × PolyList (ℕ × ℕ)) =>
      0 ≤ x.2.eval (colourPairVal x.1 c) :=
    Primrec.int_le.comp (Primrec.const 0) heval
  have hall : PrimrecPred fun x : ℕ × PolyList (ℕ × ℕ) =>
      ∀ c ∈ (List.range x.1).listsOver x.1, 0 ≤ x.2.eval (colourPairVal x.1 c) :=
    (PrimrecRel.forall_mem_list hR).comp hL Primrec.id
  refine (hdeg.and hall).computablePred.of_eq fun x => and_congr_right fun hQ => ?_
  rw [forall_nonneg_pairConn_iff_of_degree_le_one (h₁ x.1) (h₂ x.1) hQ]
  exact forall_nonneg_pairConn_iff_colour.symm


end Percolation
