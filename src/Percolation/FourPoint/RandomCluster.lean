/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ClusterCount.Basic
public import Percolation.FourPoint.Defs
public import Percolation.Network.Operations

/-!
# The random-cluster model and the four-point covariance

For a finite bond network `G`, a number `q ≥ 0`, and positive weights `u e` of the edges, the
random-cluster model gives the configuration `ω` the probability
`q ^ cyc(ω) ∏_{e open} u e / Z_G`, where `cyc(ω)` is the number of independent cycles of `ω`
(`Network.numCycles`). For `q = 1` the edges are independent; for `q = 0` the configuration is a
random forest.

* `Network.IsBond.rcWeight_update_true`: opening the closed edge `e` multiplies the weight by `u e`,
  and by another factor `q` if the ends of `e` are already joined.
* `Network.IsBond.rcCov_addTwo`: add to `G` an edge `f₁` between `a` and `b` with the weight `u₁`
  and an edge `f₂` between `c` and `d` with the weight `u₂`, and let `H` be the new network. Then
  `Cov_H(f₁ open, f₂ open) = u₁ u₂ (1 - q) / (Z_H / Z_G)² ((1 - q) v - ε)`, where `v` is the
  covariance of the events `a ↔ b` and `c ↔ d` and `ε` is the probability of a crossing, both in the
  random-cluster model on `G`.
* `Network.forall_rcCov_open_nonpos_iff`: hence, for `0 ≤ q < 1`, the conjecture that any two edges
  of any finite graph are negatively correlated in the random-cluster model is equivalent to the
  four-point inequality `(1 - q) v ≤ ε` for all finite graphs, positive weights, and vertices.

Source: the chapter on four points of the book *Monotone Functions of Independent Bits*.
-/

@[expose] public section

open Finset

namespace Percolation.Network

variable {V E : Type*} [Fintype V] [Fintype E] {G : Network V E} {q : ℝ} {u : E → ℝ}

/-! ### The number of independent cycles -/

/-- The number `|ω| - |V| + (number of clusters)` of independent cycles of a configuration of a
bond network. -/
noncomputable def numCycles (G : Network V E) (ω : E → Bool) : ℕ :=
  #{e | ω e = true} + G.numClusters ω - Fintype.card V

/-- Unfolding of `Network.numCycles`. -/
theorem numCycles_def (G : Network V E) (ω : E → Bool) :
    G.numCycles ω = #{e | ω e = true} + G.numClusters ω - Fintype.card V :=
  rfl

/-- Opening a closed edge adds one open edge. -/
private theorem card_open_update_true [DecidableEq E] {ω : E → Bool} {e : E} (he : ω e = false) :
    #{f | Function.update ω e true f = true} = #{f | ω f = true} + 1 := by
  rw [← card_insert_of_notMem (s := ({f | ω f = true} : Finset E)) (a := e) (by simp [he])]
  congr 1
  ext f
  rcases eq_or_ne f e with rfl | hf <;> simp [*]

/-- The number of cycles is not negative: there are at least `|V| - |ω|` clusters. -/
theorem IsBond.card_le_card_open_add_numClusters (hG : G.IsBond) (ω : E → Bool) :
    Fintype.card V ≤ #{e | ω e = true} + G.numClusters ω := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, #{e | ω e = true} = n := ⟨_, rfl⟩
  rw [hn]
  induction n generalizing ω with
  | zero =>
    have hω : ω = fun _ => false := funext fun e => by
      simpa using filter_eq_empty_iff.1 (card_eq_zero.1 hn) (mem_univ e)
    rw [hω, numClusters, conn_false, zero_add, Nat.card_congr Setoid.quotientBotEquiv,
      Nat.card_eq_fintype_card]
  | succ n ih =>
    obtain ⟨e, he⟩ : ({e | ω e = true} : Finset E).Nonempty :=
      card_pos.1 (hn.symm ▸ n.succ_pos)
    replace he : ω e = true := (mem_filter.1 he).2
    -- close the open edge `e` and open it again
    obtain ⟨ω', hω', hω⟩ : ∃ ω' : E → Bool, ω' e = false ∧ ω = Function.update ω' e true :=
      ⟨Function.update ω e false, Function.update_self .., by
        rw [Function.update_idem, ← he, Function.update_eq_self]⟩
    have hcard := card_open_update_true hω'
    rw [← hω, hn] at hcard
    have h := ih ω' (Nat.succ_injective hcard).symm
    rw [hω]
    by_cases hl : G.Linked ω' e
    · rw [numClusters_update_true_of_linked hl]
      omega
    · have := hG.numClusters_update_true_add_one hl
      omega

open Classical in
/-- Opening a closed edge makes one more cycle if its ends are already joined, and none
otherwise. -/
theorem IsBond.numCycles_update_true [DecidableEq E] (hG : G.IsBond) {ω : E → Bool} {e : E}
    (he : ω e = false) : G.numCycles (Function.update ω e true) =
      G.numCycles ω + if G.Linked ω e then 1 else 0 := by
  have h := hG.card_le_card_open_add_numClusters ω
  rw [numCycles, numCycles, card_open_update_true he]
  split_ifs with hl
  · rw [numClusters_update_true_of_linked hl]
    omega
  · have := hG.numClusters_update_true_add_one hl
    omega

/-- Without open edges there are no cycles. -/
theorem numCycles_false (G : Network V E) : G.numCycles (fun _ => false) = 0 := by
  rw [numCycles, numClusters, conn_false, Nat.card_congr (Setoid.quotientBotEquiv),
    Nat.card_eq_fintype_card]
  simp

/-! ### The random-cluster model -/

/-- The weight `q ^ cyc(ω) ∏_{e open} u e` of a configuration, with `0 ^ 0 = 1`. -/
noncomputable def rcWeight (G : Network V E) (q : ℝ) (u : E → ℝ) (ω : E → Bool) : ℝ :=
  q ^ G.numCycles ω * ∏ e, if ω e = true then u e else 1

section Mean

variable [DecidableEq E]

/-- The sum of all weights. -/
noncomputable def rcPartition (G : Network V E) (q : ℝ) (u : E → ℝ) : ℝ :=
  ∑ ω, G.rcWeight q u ω

/-- The mean of `f` in the random-cluster model. -/
noncomputable def rcExp (G : Network V E) (q : ℝ) (u : E → ℝ) (f : (E → Bool) → ℝ) : ℝ :=
  (∑ ω, G.rcWeight q u ω * f ω) / G.rcPartition q u

/-- The covariance of `f` and `g` in the random-cluster model. -/
noncomputable def rcCov (G : Network V E) (q : ℝ) (u : E → ℝ) (f g : (E → Bool) → ℝ) : ℝ :=
  G.rcExp q u (fun ω => f ω * g ω) - G.rcExp q u f * G.rcExp q u g

omit [DecidableEq E] in
/-- The weights are nonnegative. -/
theorem rcWeight_nonneg (G : Network V E) (hq : 0 ≤ q) (hu : ∀ e, 0 ≤ u e) (ω : E → Bool) :
    0 ≤ G.rcWeight q u ω :=
  mul_nonneg (pow_nonneg hq _) (prod_nonneg fun e _ => by
    split_ifs
    exacts [hu e, zero_le_one])

/-- The sum of the weights is positive: the configuration without open edges has weight `1`. -/
theorem rcPartition_pos (G : Network V E) (hq : 0 ≤ q) (hu : ∀ e, 0 ≤ u e) :
    0 < G.rcPartition q u := by
  refine sum_pos' (fun ω _ => G.rcWeight_nonneg hq hu ω) ⟨fun _ => false, mem_univ _, ?_⟩
  simp [rcWeight, numCycles_false]

open Classical in
/-- **Opening one edge**: opening the closed edge `e` multiplies the weight by `u e`, and by another
factor `q` if the ends of `e` are already joined. -/
theorem IsBond.rcWeight_update_true (hG : G.IsBond) {ω : E → Bool} {e : E}
    (he : ω e = false) : G.rcWeight q u (Function.update ω e true) =
      G.rcWeight q u ω * (u e * if G.Linked ω e then q else 1) := by
  have hprod : (∏ f, if Function.update ω e true f = true then u f else 1) =
      u e * ∏ f, if ω f = true then u f else 1 := by
    rw [← mul_prod_erase univ _ (mem_univ e), ← mul_prod_erase univ
      (fun f => if ω f = true then u f else 1) (mem_univ e)]
    simp only [Function.update_self, ite_true, he, Bool.false_eq_true, ite_false, one_mul]
    exact congrArg _ (prod_congr rfl fun f hf => by rw [Function.update_of_ne (mem_erase.1 hf).1])
  rw [rcWeight, rcWeight, hG.numCycles_update_true he, hprod, pow_add]
  split_ifs
  · ring
  · ring

/-! ### Two new edges -/

section AddTwo

variable [DecidableEq V] {a b c d : V} {u₁ u₂ : ℝ}

/-- The network `G` with two new edges, one between `a` and `b` and one between `c` and `d`. -/
def addTwo (G : Network V E) (a b c d : V) : Network V (E ⊕ Fin 2) :=
  G.union ⟨![{a, b}, {c, d}]⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The new network is a bond network. -/
theorem IsBond.addTwo (hG : G.IsBond) (a b c d : V) : (G.addTwo a b c d).IsBond :=
  isBond_union hG fun i => by fin_cases i <;> exact card_le_two

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- With both new edges closed the clusters are those of `G`. -/
private theorem conn_addTwo (ω : E → Bool) :
    (G.addTwo a b c d).conn (Sum.elim ω ![false, false]) = G.conn ω := by
  have h : (fun i : Fin 2 => (Sum.elim ω ![false, false] : E ⊕ Fin 2 → Bool) (.inr i)) =
      fun _ => false := funext fun i => by fin_cases i <;> rfl
  rw [addTwo, conn_union, h, conn_false, sup_bot_eq]
  rfl

omit [DecidableEq E] in
/-- With both new edges closed the weight is that of `G`. -/
private theorem rcWeight_addTwo_false (ω : E → Bool) :
    (G.addTwo a b c d).rcWeight q (Sum.elim u ![u₁, u₂]) (Sum.elim ω ![false, false]) =
      G.rcWeight q u ω := by
  have hcard : #{e | (Sum.elim ω ![false, false] : E ⊕ Fin 2 → Bool) e = true} =
      #{e | ω e = true} := by
    rw [card_filter, card_filter, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.false_eq_true, ite_false, add_zero]
    rfl
  rw [rcWeight, rcWeight, numCycles, numCycles, hcard, numClusters, numClusters, conn_addTwo,
    Fintype.prod_sum_type, Fin.prod_univ_two]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_eq_true, ite_false, mul_one]
  rfl

omit [DecidableEq E] in
open Classical in
/-- **The weights with two new edges.** The factors are `u₁ (1 - (1 - q) 1_A)` and
`u₂ (1 - (1 - q) 1_B)` for one new edge, and
`u₁ u₂ ((1 - (1 - q) 1_A) (1 - (1 - q) 1_B) - (1 - q) 1_X)` for both, where `A` and `B` are the
events `a ↔ b` and `c ↔ d`, and `X` is a crossing. -/
private theorem rcWeight_addTwo (hG : G.IsBond) (q : ℝ) (u : E → ℝ) (u₁ u₂ : ℝ) (ω : E → Bool) :
    (G.addTwo a b c d).rcWeight q (Sum.elim u ![u₁, u₂]) (Sum.elim ω ![true, false]) =
        G.rcWeight q u ω * (u₁ * (1 - (1 - q) * if G.conn ω a b then 1 else 0)) ∧
      (G.addTwo a b c d).rcWeight q (Sum.elim u ![u₁, u₂]) (Sum.elim ω ![false, true]) =
        G.rcWeight q u ω * (u₂ * (1 - (1 - q) * if G.conn ω c d then 1 else 0)) ∧
      (G.addTwo a b c d).rcWeight q (Sum.elim u ![u₁, u₂]) (Sum.elim ω ![true, true]) =
        G.rcWeight q u ω * (u₁ * u₂ *
          ((1 - (1 - q) * if G.conn ω a b then 1 else 0) *
            (1 - (1 - q) * if G.conn ω c d then 1 else 0) -
              (1 - q) * if IsCrossing (G.conn ω) a b c d then 1 else 0)) := by
  have hH := hG.addTwo a b c d
  have e₁ : (Sum.elim ω ![true, false] : E ⊕ Fin 2 → Bool) =
      Function.update (Sum.elim ω ![false, false]) (.inr 0) true := by
    ext (e | i)
    · simp
    · fin_cases i <;> simp
  have e₂ : (Sum.elim ω ![false, true] : E ⊕ Fin 2 → Bool) =
      Function.update (Sum.elim ω ![false, false]) (.inr 1) true := by
    ext (e | i)
    · simp
    · fin_cases i <;> simp
  have e₃ : (Sum.elim ω ![true, true] : E ⊕ Fin 2 → Bool) =
      Function.update (Sum.elim ω ![true, false]) (.inr 1) true := by
    ext (e | i)
    · simp
    · fin_cases i <;> simp
  have hm₁ : (G.addTwo a b c d).members (.inr 0) = {a, b} := rfl
  have hm₂ : (G.addTwo a b c d).members (.inr 1) = {c, d} := rfl
  have hc₁ : (G.addTwo a b c d).conn (Sum.elim ω ![true, false]) =
      G.conn ω ⊔ Setoid.block {a, b} := by
    rw [e₁, conn_update_true_eq_sup, conn_addTwo, hm₁, coe_pair]
  have hl₁ : (G.addTwo a b c d).Linked (Sum.elim ω ![false, false]) (.inr 0) ↔ G.conn ω a b := by
    rw [linked_iff_of_members_eq hm₁, conn_addTwo]
  have hl₂ : (G.addTwo a b c d).Linked (Sum.elim ω ![false, false]) (.inr 1) ↔ G.conn ω c d := by
    rw [linked_iff_of_members_eq hm₂, conn_addTwo]
  -- the ends of the second edge when the first one is open
  have hl₃ : (G.addTwo a b c d).Linked (Sum.elim ω ![true, false]) (.inr 1) ↔
      G.conn ω c d ∨ IsCrossing (G.conn ω) a b c d := by
    rw [linked_iff_of_members_eq hm₂, hc₁, Setoid.sup_block_pair_iff', ← isCrossing_swap_pairs,
      IsCrossing, (G.conn ω).comm' (x := b) (y := d), (G.conn ω).comm' (x := a) (y := d)]
    tauto
  have w₁ := hH.rcWeight_update_true (q := q) (u := Sum.elim u ![u₁, u₂])
    (ω := Sum.elim ω ![false, false]) (e := .inr 0) rfl
  have w₂ := hH.rcWeight_update_true (q := q) (u := Sum.elim u ![u₁, u₂])
    (ω := Sum.elim ω ![false, false]) (e := .inr 1) rfl
  have w₃ := hH.rcWeight_update_true (q := q) (u := Sum.elim u ![u₁, u₂])
    (ω := Sum.elim ω ![true, false]) (e := .inr 1) rfl
  rw [← e₁, rcWeight_addTwo_false] at w₁
  rw [← e₂, rcWeight_addTwo_false] at w₂
  rw [← e₃, w₁] at w₃
  rw [if_congr hl₁ rfl rfl] at w₁ w₃
  rw [if_congr hl₂ rfl rfl] at w₂
  rw [if_congr hl₃ rfl rfl] at w₃
  simp only [Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at w₁ w₂ w₃
  refine ⟨w₁.trans ?_, w₂.trans ?_, w₃.trans ?_⟩
  · split_ifs <;> ring
  · split_ifs <;> ring
  · -- in a crossing neither pair is joined
    by_cases hX : IsCrossing (G.conn ω) a b c d
    · have hA : ¬G.conn ω a b := hX.1
      have hB : ¬G.conn ω c d := (isCrossing_swap_pairs.2 hX).1
      simp only [hA, hB, hX, or_true, ite_true, ite_false]
      ring
    · simp only [hX, or_false, ite_false]
      split_ifs <;> ring

omit [Fintype V] [DecidableEq V] in
/-- A sum over the configurations with two more edges. -/
private theorem sum_sumElim_fin_two (F : (E ⊕ Fin 2 → Bool) → ℝ) :
    ∑ η, F η = ∑ ω : E → Bool, (F (Sum.elim ω ![false, false]) + F (Sum.elim ω ![true, false]) +
      F (Sum.elim ω ![false, true]) + F (Sum.elim ω ![true, true])) := by
  rw [← (Equiv.sumArrowEquivProdArrow E (Fin 2) Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change F (Sum.elim ω ![true, true]) + F (Sum.elim ω ![true, false]) +
    (F (Sum.elim ω ![false, true]) + F (Sum.elim ω ![false, false])) = _
  ring

/-- **Two new edges in the random-cluster model.** Let `H` arise from the bond network `G` by adding
an edge `f₁` between `a` and `b` with the weight `u₁` and an edge `f₂` between `c` and `d` with the
weight `u₂`. Let `v` be the covariance of the events `a ↔ b` and `c ↔ d`, and `ε` the probability of
a crossing, in the random-cluster model on `G`. Then
`Cov_H(f₁ open, f₂ open) = u₁ u₂ (1 - q) / (Z_H / Z_G)² ((1 - q) v - ε)`. -/
theorem IsBond.rcCov_addTwo (hG : G.IsBond) (hq : 0 ≤ q) (hu : ∀ e, 0 ≤ u e) (hu₁ : 0 ≤ u₁)
    (hu₂ : 0 ≤ u₂) (a b c d : V) :
    (G.addTwo a b c d).rcCov q (Sum.elim u ![u₁, u₂]) ({η | η (.inr 0) = true}.indicator 1)
        ({η | η (.inr 1) = true}.indicator 1) =
      u₁ * u₂ * (1 - q) /
          ((G.addTwo a b c d).rcPartition q (Sum.elim u ![u₁, u₂]) / G.rcPartition q u) ^ 2 *
        ((1 - q) * G.rcCov q u ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) -
          G.rcExp q u ({ω | IsCrossing (G.conn ω) a b c d}.indicator 1)) := by
  classical
  have hZ : 0 < G.rcPartition q u := G.rcPartition_pos hq hu
  have hZH : 0 < (G.addTwo a b c d).rcPartition q (Sum.elim u ![u₁, u₂]) :=
    rcPartition_pos _ hq fun e => by
      rcases e with e | i
      · exact hu e
      · fin_cases i
        exacts [hu₁, hu₂]
  -- the sums over the configurations of `G`
  set A : (E → Bool) → ℝ := {ω | G.conn ω a b}.indicator 1 with hA
  set B : (E → Bool) → ℝ := {ω | G.conn ω c d}.indicator 1 with hB
  set X : (E → Bool) → ℝ := {ω | IsCrossing (G.conn ω) a b c d}.indicator 1 with hX
  set W := (G.addTwo a b c d).rcWeight q (Sum.elim u ![u₁, u₂]) with hW
  have h₀ (ω : E → Bool) : W (Sum.elim ω ![false, false]) = G.rcWeight q u ω :=
    rcWeight_addTwo_false ω
  have h₁ (ω : E → Bool) : W (Sum.elim ω ![true, false]) =
      G.rcWeight q u ω * (u₁ * (1 - (1 - q) * A ω)) := (rcWeight_addTwo hG q u u₁ u₂ ω).1
  have h₂ (ω : E → Bool) : W (Sum.elim ω ![false, true]) =
      G.rcWeight q u ω * (u₂ * (1 - (1 - q) * B ω)) := (rcWeight_addTwo hG q u u₁ u₂ ω).2.1
  have h₃ (ω : E → Bool) : W (Sum.elim ω ![true, true]) = G.rcWeight q u ω *
      (u₁ * u₂ * ((1 - (1 - q) * A ω) * (1 - (1 - q) * B ω) - (1 - q) * X ω)) :=
    (rcWeight_addTwo hG q u u₁ u₂ ω).2.2
  set P := G.rcPartition q u with hP
  set α := ∑ ω, G.rcWeight q u ω * A ω with hα
  set β := ∑ ω, G.rcWeight q u ω * B ω with hβ
  set γ := ∑ ω, G.rcWeight q u ω * (A ω * B ω) with hγ
  set ξ := ∑ ω, G.rcWeight q u ω * X ω with hξ
  have z₁ : ∑ ω, W (Sum.elim ω ![true, false]) = u₁ * (P - (1 - q) * α) := by
    simp only [hP, hα, rcPartition, h₁, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  have z₂ : ∑ ω, W (Sum.elim ω ![false, true]) = u₂ * (P - (1 - q) * β) := by
    simp only [hP, hβ, rcPartition, h₂, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  have z₃ : ∑ ω, W (Sum.elim ω ![true, true]) =
      u₁ * u₂ * (P - (1 - q) * α - (1 - q) * β + (1 - q) ^ 2 * γ - (1 - q) * ξ) := by
    simp only [hP, hα, hβ, hγ, hξ, rcPartition, h₃, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun ω _ => by ring
  have hZ' : (G.addTwo a b c d).rcPartition q (Sum.elim u ![u₁, u₂]) =
      P + ∑ ω, W (Sum.elim ω ![true, false]) + ∑ ω, W (Sum.elim ω ![false, true]) +
        ∑ ω, W (Sum.elim ω ![true, true]) := by
    rw [rcPartition, sum_sumElim_fin_two]
    simp only [sum_add_distrib, ← hW, h₀, hP, rcPartition]
  have n₁ : ∑ η, W η * ({η | η (.inr 0) = true} : Set (E ⊕ Fin 2 → Bool)).indicator 1 η =
      ∑ ω, W (Sum.elim ω ![true, false]) + ∑ ω, W (Sum.elim ω ![true, true]) := by
    rw [sum_sumElim_fin_two, ← sum_add_distrib]
    exact sum_congr rfl fun ω _ => by simp [Set.indicator_apply]
  have n₂ : ∑ η, W η * ({η | η (.inr 1) = true} : Set (E ⊕ Fin 2 → Bool)).indicator 1 η =
      ∑ ω, W (Sum.elim ω ![false, true]) + ∑ ω, W (Sum.elim ω ![true, true]) := by
    rw [sum_sumElim_fin_two, ← sum_add_distrib]
    exact sum_congr rfl fun ω _ => by simp
  have n₃ : ∑ η, W η * (({η | η (.inr 0) = true} : Set (E ⊕ Fin 2 → Bool)).indicator 1 η *
      ({η | η (.inr 1) = true} : Set (E ⊕ Fin 2 → Bool)).indicator 1 η) =
        ∑ ω, W (Sum.elim ω ![true, true]) := by
    rw [sum_sumElim_fin_two]
    exact sum_congr rfl fun ω _ => by simp [Set.indicator_apply]
  simp only [rcCov, rcExp, ← hW, n₁, n₂, n₃, ← hα, ← hβ, ← hγ, ← hξ, ← hP]
  set Z := (G.addTwo a b c d).rcPartition q (Sum.elim u ![u₁, u₂])
  -- `z₁₁ Z - (z₁₁ + z₁₀) (z₁₁ + z₀₁) = z₁₁ z₀₀ - z₁₀ z₀₁`
  set s₁ := ∑ ω, W (Sum.elim ω ![true, false])
  set s₂ := ∑ ω, W (Sum.elim ω ![false, true])
  set s₃ := ∑ ω, W (Sum.elim ω ![true, true])
  have hcov : s₃ / Z - (s₁ + s₃) / Z * ((s₂ + s₃) / Z) = (s₃ * P - s₁ * s₂) / Z ^ 2 := by
    rw [div_mul_div_comm, ← sq, div_sub_div _ _ hZH.ne' (pow_ne_zero 2 hZH.ne'),
      div_eq_div_iff (mul_ne_zero hZH.ne' (pow_ne_zero 2 hZH.ne')) (pow_ne_zero 2 hZH.ne')]
    rw [hZ']
    ring
  rw [hcov, z₁, z₂, z₃]
  field_simp
  ring

/-- For `0 ≤ q < 1` the two new edges are not positively correlated exactly when
`(1 - q) v ≤ ε`. -/
theorem IsBond.rcCov_addTwo_nonpos_iff (hG : G.IsBond) (hq : 0 ≤ q) (hq1 : q < 1)
    (hu : ∀ e, 0 ≤ u e) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (a b c d : V) :
    (G.addTwo a b c d).rcCov q (Sum.elim u ![u₁, u₂]) ({η | η (.inr 0) = true}.indicator 1)
        ({η | η (.inr 1) = true}.indicator 1) ≤ 0 ↔
      (1 - q) * G.rcCov q u ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
        G.rcExp q u ({ω | IsCrossing (G.conn ω) a b c d}.indicator 1) := by
  have hZH : 0 < (G.addTwo a b c d).rcPartition q (Sum.elim u ![u₁, u₂]) :=
    rcPartition_pos _ hq fun e => by
      rcases e with e | i
      · exact hu e
      · fin_cases i
        exacts [hu₁.le, hu₂.le]
  have hfac : 0 < u₁ * u₂ * (1 - q) /
      ((G.addTwo a b c d).rcPartition q (Sum.elim u ![u₁, u₂]) / G.rcPartition q u) ^ 2 :=
    div_pos (mul_pos (mul_pos hu₁ hu₂) (sub_pos.2 hq1))
      (pow_pos (div_pos hZH (G.rcPartition_pos hq hu)) 2)
  rw [hG.rcCov_addTwo hq hu hu₁.le hu₂.le, mul_nonpos_iff_pos_imp_nonpos, sub_nonpos]
  exact ⟨fun h => h.1 hfac, fun h => ⟨fun _ => h, fun _ => hfac.le⟩⟩

end AddTwo

/-! ### The equivalence -/

section Relabel

variable {E' : Type*} [Fintype E'] [DecidableEq E']

omit [DecidableEq E] [DecidableEq E'] in
/-- The weights do not depend on the names of the edges. -/
private theorem rcWeight_comp (σ : E' ≃ E) (ω : E → Bool) :
    (G.comp σ).rcWeight q (u ∘ σ) (ω ∘ σ) = G.rcWeight q u ω := by
  have hcard : #{e | (ω ∘ σ) e = true} = #{e | ω e = true} :=
    card_equiv σ fun e => by simp
  rw [rcWeight, rcWeight, numCycles, numCycles, hcard, numClusters, numClusters, conn_comp]
  exact congrArg _ (σ.prod_comp fun e => if ω e = true then u e else 1)

/-- The means do not depend on the names of the edges. -/
private theorem rcExp_comp (σ : E' ≃ E) (f : (E' → Bool) → ℝ) :
    (G.comp σ).rcExp q (u ∘ σ) f = G.rcExp q u fun ω => f (ω ∘ σ) := by
  have h (F : (E' → Bool) → ℝ) : ∑ ω, F ω = ∑ ω : E → Bool, F (ω ∘ σ) :=
    ((σ.symm.arrowCongr (Equiv.refl Bool)).sum_comp F).symm
  rw [rcExp, rcExp, rcPartition, rcPartition, h, h]
  simp only [rcWeight_comp]

end Relabel

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Two different edges of a network can be split off: the network arises from the network of the
other edges by adding these two. -/
private theorem exists_equiv_comp_eq_addTwo [DecidableEq V] (H : Network V E) {f₁ f₂ : E}
    (hf : f₁ ≠ f₂) {a b c d : V} (h₁ : H.members f₁ = {a, b}) (h₂ : H.members f₂ = {c, d}) :
    ∃ σ : {e // e ≠ f₁ ∧ e ≠ f₂} ⊕ Fin 2 ≃ E, σ (.inr 0) = f₁ ∧ σ (.inr 1) = f₂ ∧
      (∀ e, σ (.inl e) = e) ∧
        H.comp σ = (H.comp ((↑) : {e // e ≠ f₁ ∧ e ≠ f₂} → E)).addTwo a b c d := by
  refine ⟨Equiv.ofBijective (Sum.elim (↑) ![f₁, f₂]) ⟨?_, fun e => ?_⟩, rfl, rfl, fun _ => rfl, ?_⟩
  · refine Function.Injective.sumElim Subtype.val_injective (fun i j h => ?_) fun e i h => ?_
    · fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hf | exact absurd h hf.symm
    · fin_cases i
      exacts [e.property.1 h, e.property.2 h]
  · by_cases h1 : e = f₁
    · exact ⟨.inr 0, h1.symm⟩
    · by_cases h2 : e = f₂
      · exact ⟨.inr 1, h2.symm⟩
      · exact ⟨.inl ⟨e, h1, h2⟩, rfl⟩
  · refine Network.ext (funext fun e => ?_)
    rcases e with e | i
    · rfl
    · fin_cases i
      exacts [h₁, h₂]

/-- The covariance of two edges of a network in terms of the network of the other edges. -/
private theorem rcCov_eq_rcCov_addTwo [DecidableEq V] (H : Network V E) (q : ℝ) (u : E → ℝ)
    {f₁ f₂ : E} (hf : f₁ ≠ f₂) {a b c d : V} (h₁ : H.members f₁ = {a, b})
    (h₂ : H.members f₂ = {c, d}) :
    H.rcCov q u ({ω | ω f₁ = true}.indicator 1) ({ω | ω f₂ = true}.indicator 1) =
      ((H.comp ((↑) : {e // e ≠ f₁ ∧ e ≠ f₂} → E)).addTwo a b c d).rcCov q
        (Sum.elim (fun e : {e // e ≠ f₁ ∧ e ≠ f₂} => u e) ![u f₁, u f₂])
        ({η | η (.inr 0) = true}.indicator 1) ({η | η (.inr 1) = true}.indicator 1) := by
  obtain ⟨σ, hσ₁, hσ₂, hσ, hcomp⟩ := H.exists_equiv_comp_eq_addTwo hf h₁ h₂
  have hu : (Sum.elim (fun e : {e // e ≠ f₁ ∧ e ≠ f₂} => u e) ![u f₁, u f₂] :
      {e // e ≠ f₁ ∧ e ≠ f₂} ⊕ Fin 2 → ℝ) = u ∘ σ := by
    funext e
    rcases e with e | i
    · exact (congrArg u (hσ e)).symm
    · fin_cases i
      exacts [(congrArg u hσ₁).symm, (congrArg u hσ₂).symm]
  have hind (i : Fin 2) (e : E) (he : σ (.inr i) = e) (ω : E → Bool) :
      ({η | η (.inr i) = true} : Set ({e // e ≠ f₁ ∧ e ≠ f₂} ⊕ Fin 2 → Bool)).indicator
        (1 : ({e // e ≠ f₁ ∧ e ≠ f₂} ⊕ Fin 2 → Bool) → ℝ) (ω ∘ σ) =
          ({ω | ω e = true} : Set (E → Bool)).indicator 1 ω := by
    subst he
    rfl
  rw [← hcomp, hu, rcCov, rcCov, rcExp_comp, rcExp_comp, rcExp_comp]
  simp only [hind 0 f₁ hσ₁, hind 1 f₂ hσ₂]

end Mean

universe v

/-- **Repulsion of edges is a four-point inequality.** Let `0 ≤ q < 1`. The following two statements
are equivalent. A finite graph is a network whose edges have the form `{a, b}`; loops and parallel
edges are allowed.

* In the random-cluster model with positive weights on any finite graph, any two different edges are
  not positively correlated.
* In the random-cluster model with positive weights on any finite graph, `(1 - q) v ≤ ε` for any
  vertices `a`, `b`, `c`, `d`, where `v` is the covariance of `a ↔ b` and `c ↔ d`, and `ε` is the
  probability of a crossing. -/
theorem forall_rcCov_open_nonpos_iff {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    (∀ (V E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (H : Network V E),
        (∀ e, ∃ a b, H.members e = {a, b}) → ∀ u : E → ℝ, (∀ e, 0 < u e) → ∀ f₁ f₂, f₁ ≠ f₂ →
          H.rcCov q u ({ω | ω f₁ = true}.indicator 1) ({ω | ω f₂ = true}.indicator 1) ≤ 0) ↔
      ∀ (V E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Network V E),
        (∀ e, ∃ a b, G.members e = {a, b}) → ∀ u : E → ℝ, (∀ e, 0 < u e) → ∀ a b c d : V,
          (1 - q) * G.rcCov q u ({ω | G.conn ω a b}.indicator 1)
              ({ω | G.conn ω c d}.indicator 1) ≤
            G.rcExp q u ({ω | IsCrossing (G.conn ω) a b c d}.indicator 1) := by
  have hbond {V E : Type v} [DecidableEq V] {G : Network V E}
      (h : ∀ e, ∃ a b, G.members e = {a, b}) : G.IsBond := fun e => by
    obtain ⟨a, b, he⟩ := h e
    rw [he]
    exact card_le_two
  constructor
  · intro h V E _ _ _ _ G hG u hu a b c d
    refine ((hbond hG).rcCov_addTwo_nonpos_iff hq hq1 (fun e => (hu e).le) one_pos one_pos
      a b c d).1 (h V (E ⊕ Fin 2) _ (fun e => ?_) _ (fun e => ?_) _ _ (by simp))
    · rcases e with e | i
      · exact hG e
      · fin_cases i
        exacts [⟨a, b, rfl⟩, ⟨c, d, rfl⟩]
    · rcases e with e | i
      · exact hu e
      · fin_cases i
        exacts [one_pos, one_pos]
  · intro h V E _ _ _ _ H hH u hu f₁ f₂ hf
    obtain ⟨a, b, h₁⟩ := hH f₁
    obtain ⟨c, d, h₂⟩ := hH f₂
    have hG : ∀ e, ∃ a b, (H.comp ((↑) : {e // e ≠ f₁ ∧ e ≠ f₂} → E)).members e = {a, b} :=
      fun e => hH e
    rw [H.rcCov_eq_rcCov_addTwo q u hf h₁ h₂]
    exact ((hbond hG).rcCov_addTwo_nonpos_iff hq hq1 (fun e => (hu e).le) (hu f₁) (hu f₂)
      a b c d).2 (h _ _ _ hG _ (fun e => hu e) a b c d)

end Percolation.Network
