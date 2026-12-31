/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import BernoulliCube.Product
public import Percolation.Giant.Defs

/-!
# The hub network of the soft mass

Outline: `GUIDE.md` §8.2. Source: the joined instance of the unique-giant concentration result
(the joiner is an anchor, items 1–3), refined by parallel hub edges as in Proof §3 of the universal
soft-mass variance bound.

Let `G` be a network on `V`, `w` a weight, `Λ ≥ 0` and `M ≥ 1`. The hub network `G.hub M` has the
vertices `some v` and a hub `none`, the hyperedges of `G`, and `M` parallel hub edges `(v, i)` that
join `v` to the hub. A hub edge at `v` is open with probability `1 - exp (-Λ w v / M)`
(`markBias`). A vertex with an open hub edge is marked; it is marked with probability
`1 - exp (-Λ w v)`, independently of the other vertices and for every `M`.

* `Network.hub_conn_some_none_iff`: `v` is joined to the hub exactly when an open hub edge ends in
  the cluster of `v` in `G`.
* `bernProb_markBias_hub_conn`: given the configuration `ω` of `G`, this has probability
  `1 - exp (-Λ w(K_v))`; hence the soft mass is the conditional mean of the hub mass
  (`bernExp_markBias_hubMass`).
* `bernCov_markBias_hubInd_of_conn`, `bernCov_markBias_hubInd_nonneg`: the conditional covariance
  of the connections of `x` and `y` to the hub is `e^{-a}(1 - e^{-a})`, `a = Λ w(K_x)`, if `x` and
  `y` are joined, and nonnegative (Harris) otherwise.
* `bernExp_markBias_marksIn`: the marks in a set `C` form a Bernoulli product.
* `bernProb_markBias_oneOpenAt`: the probability that exactly one hub edge at `C` is open, at a
  vertex `v` with a property `F`, is `e^{-Λ w(C)} ∑_{v ∈ C, F v} M (e^{Λ w v / M} - 1)`.

Two facts on Bernoulli products from the cube library carry the proofs: the law of total covariance
(`BernoulliCube.bernCov_sumElim`) and the law of functions of disjoint blocks of coordinates
(`BernoulliCube.bernExp_comp_blocks`).
-/

@[expose] public section

open Finset

open BernoulliCube

namespace Percolation

namespace Network

variable {V E : Type*} [DecidableEq V]

/-- The **hub network**: the vertices `some v` of `G` and a hub `none`, the hyperedges of `G`, and
`M` parallel hub edges `(v, i)` that join `v` to the hub. -/
def hub (G : Network V E) (M : ℕ) : Network (Option V) (E ⊕ V × Fin M) where
  members := Sum.elim (fun e => (G.members e).map Function.Embedding.some)
    fun j => {none, some j.1}

/-- The hyperedges of `G` in the hub network. -/
@[simp]
theorem hub_members_inl (G : Network V E) (M : ℕ) (e : E) :
    (G.hub M).members (.inl e) = (G.members e).map Function.Embedding.some :=
  rfl

/-- A hub edge joins its vertex to the hub. -/
@[simp]
theorem hub_members_inr (G : Network V E) (M : ℕ) (j : V × Fin M) :
    (G.hub M).members (.inr j) = {none, some j.1} :=
  rfl

/-- The hub network of a bond network is a bond network. -/
theorem IsBond.hub {G : Network V E} (hG : G.IsBond) (M : ℕ) : (G.hub M).IsBond := by
  unfold IsBond at hG ⊢
  intro e
  cases e with
  | inl e =>
    rw [hub_members_inl, Finset.card_map]
    exact hG e
  | inr j =>
    rw [hub_members_inr]
    exact Finset.card_le_two

omit [DecidableEq V] in
private theorem conn_iff_of_conn (G : Network V E) {ω : E → Bool} {a b z : V}
    (hab : G.conn ω a b) : G.conn ω a z ↔ G.conn ω b z :=
  ⟨fun h => (G.conn ω).iseqv.trans ((G.conn ω).iseqv.symm hab) h,
    fun h => (G.conn ω).iseqv.trans hab h⟩

private theorem eqvGen_some_of_conn (G : Network V E) (M : ℕ) (ω : E → Bool)
    (ζ : V × Fin M → Bool) {a b : V} (h : Relation.EqvGen (G.Joins ω) a b) :
    Relation.EqvGen ((G.hub M).Joins (Sum.elim ω ζ)) (some a) (some b) := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, he, ha, hb⟩ := hab
    refine Relation.EqvGen.rel _ _ ⟨Sum.inl e, he, ?_, ?_⟩
    · rw [hub_members_inl, Finset.mem_map]
      exact ⟨a, ha, rfl⟩
    · rw [hub_members_inl, Finset.mem_map]
      exact ⟨b, hb, rfl⟩
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private theorem hub_joins_invariant (G : Network V E) (M : ℕ) (ω : E → Bool)
    (ζ : V × Fin M → Bool) {a b : Option V}
    (h : Relation.EqvGen ((G.hub M).Joins (Sum.elim ω ζ)) a b) :
    a.elim True (fun x => ∃ j : V × Fin M, ζ j = true ∧ G.conn ω x j.1) ↔
      b.elim True (fun x => ∃ j : V × Fin M, ζ j = true ∧ G.conn ω x j.1) := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, he, ha, hb⟩ := hab
    cases e with
    | inl f =>
      rw [hub_members_inl, Finset.mem_map] at ha hb
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨b', hb', rfl⟩ := hb
      have hc : G.conn ω a' b' := Relation.EqvGen.rel _ _ ⟨f, he, ha', hb'⟩
      change (∃ j : V × Fin M, ζ j = true ∧ G.conn ω a' j.1) ↔
        (∃ j : V × Fin M, ζ j = true ∧ G.conn ω b' j.1)
      exact exists_congr fun j => and_congr_right fun _ => conn_iff_of_conn G hc
    | inr j =>
      rw [hub_members_inr] at ha hb
      have hall : ∀ c ∈ ({none, some j.1} : Finset (Option V)),
          c.elim True (fun x => ∃ j' : V × Fin M, ζ j' = true ∧ G.conn ω x j'.1) := by
        intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact True.intro
        · obtain rfl := Finset.mem_singleton.1 hc
          exact ⟨j, he, (G.conn ω).iseqv.refl _⟩
      exact ⟨fun _ => hall b hb, fun _ => hall a ha⟩
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- **The hub cluster**: `x` is joined to the hub exactly when an open hub edge ends in the cluster
of `x`. -/
theorem hub_conn_some_none_iff (G : Network V E) {M : ℕ} {ω : E → Bool}
    {ζ : V × Fin M → Bool} {x : V} :
    (G.hub M).conn (Sum.elim ω ζ) (some x) none ↔ ∃ j : V × Fin M, ζ j = true ∧ G.conn ω x j.1 := by
  constructor
  · intro h
    exact (hub_joins_invariant G M ω ζ h).2 True.intro
  · rintro ⟨j, hj, hc⟩
    have h1 := eqvGen_some_of_conn G M ω ζ hc
    have h2 : Relation.EqvGen ((G.hub M).Joins (Sum.elim ω ζ)) (some j.1) none :=
      Relation.EqvGen.rel _ _ ⟨Sum.inr j, hj, by simp, by simp⟩
    exact Relation.EqvGen.trans _ _ _ h1 h2

/-- The indicator that `x` is joined to the hub. -/
noncomputable def hubInd (G : Network V E) (M : ℕ) (x : V) : (E ⊕ V × Fin M → Bool) → ℝ :=
  {ω' | (G.hub M).conn ω' (some x) none}.indicator 1

/-- Unfolding of `Network.hubInd`. -/
theorem hubInd_def (G : Network V E) (M : ℕ) (x : V) :
    G.hubInd M x = {ω' | (G.hub M).conn ω' (some x) none}.indicator 1 :=
  rfl

end Network

/-! ### The biases of the hub edges -/

section Marks

variable {V : Type*}

/-- The biases of the hub edges: each of the `M` hub edges at `v` is open with probability
`1 - exp (-Λ w v / M)`, so that some hub edge at `v` is open with probability
`1 - exp (-Λ w v)`. -/
noncomputable def markBias (w : V → ℝ) (Λ : ℝ) (M : ℕ) (j : V × Fin M) : ℝ :=
  1 - Real.exp (-(Λ * w j.1 / M))

/-- Unfolding of `markBias`. -/
theorem markBias_apply (w : V → ℝ) (Λ : ℝ) (M : ℕ) (j : V × Fin M) :
    markBias w Λ M j = 1 - Real.exp (-(Λ * w j.1 / M)) :=
  rfl

/-- The biases of the hub edges lie in `[0, 1]`. -/
theorem isBias_markBias {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {Λ : ℝ} (hΛ : 0 ≤ Λ) (M : ℕ) :
    IsBias (markBias w Λ M) := by
  unfold IsBias
  intro i
  have ht : 0 ≤ Λ * w i.1 / M := div_nonneg (mul_nonneg hΛ (hw _)) (Nat.cast_nonneg _)
  have h1 : Real.exp (-(Λ * w i.1 / M)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 0 < Real.exp (-(Λ * w i.1 / M)) := Real.exp_pos _
  rw [markBias_apply]
  constructor <;> linarith

variable [DecidableEq V]

/-! ### The marks -/

/-- The **marks** in `C`: the vertices of `C` with an open hub edge. -/
def marksIn {M : ℕ} (C : Finset V) (ζ : V × Fin M → Bool) (v : V) : Bool :=
  decide (v ∈ C ∧ ∃ i, ζ (v, i) = true)

/-- A vertex is marked in `C` when it lies in `C` and has an open hub edge. -/
@[simp]
theorem marksIn_eq_true {M : ℕ} {C : Finset V} {ζ : V × Fin M → Bool} {v : V} :
    marksIn C ζ v = true ↔ v ∈ C ∧ ∃ i, ζ (v, i) = true := by
  simp [marksIn]

/-- Exactly one hub edge at `C` is open. -/
def OneOpenAt {M : ℕ} (C : Finset V) (ζ : V × Fin M → Bool) : Prop :=
  ∃ j : V × Fin M, j.1 ∈ C ∧ ζ j = true ∧ ∀ j' : V × Fin M, j'.1 ∈ C → ζ j' = true → j' = j

variable [Fintype V]

/-- No hub edge at `C` is open with probability `exp (-Λ w(C))`. -/
theorem bernProb_markBias_forall_false (w : V → ℝ) (Λ : ℝ) {M : ℕ} (hM : M ≠ 0)
    (C : Finset V) :
    bernProb (markBias w Λ M) {ζ | ∀ j : V × Fin M, j.1 ∈ C → ζ j = false} =
      Real.exp (-(Λ * ∑ v ∈ C, w v)) := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have hset : {ζ : V × Fin M → Bool | ∀ j : V × Fin M, j.1 ∈ C → ζ j = false} =
      {ζ : V × Fin M → Bool | ∀ j ∈ C ×ˢ (univ : Finset (Fin M)), ζ j = false} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Finset.mem_product, Finset.mem_univ, and_true]
  have hpv : ∀ v : V, ∏ i : Fin M, (1 - markBias w Λ M (v, i)) = Real.exp (-(Λ * w v)) := by
    intro v
    simp only [markBias_apply, sub_sub_cancel, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  rw [hset, bernProb_forall_mem_false, Finset.prod_product]
  refine (Finset.prod_congr rfl fun v _ => hpv v).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]

/-- **The connection to the hub, given the network configuration**: `x` is joined to the hub with
probability `1 - exp (-Λ w(K_x))`. -/
theorem bernProb_markBias_hub_conn {E : Type*} (G : Network V E) (w : V → ℝ) (Λ : ℝ) {M : ℕ}
    (hM : M ≠ 0) (ω : E → Bool) (x : V) :
    bernProb (markBias w Λ M) {ζ | (G.hub M).conn (Sum.elim ω ζ) (some x) none} =
      1 - Real.exp (-(Λ * (G.conn ω).mass w {x})) := by
  have hcompl : {ζ : V × Fin M → Bool | (G.hub M).conn (Sum.elim ω ζ) (some x) none}ᶜ =
      {ζ : V × Fin M → Bool | ∀ j : V × Fin M, j.1 ∈ G.cluster ω {x} → ζ j = false} := by
    ext ζ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Network.hub_conn_some_none_iff,
      Network.mem_cluster, Finset.mem_singleton, exists_eq_left]
    constructor
    · intro h j hj
      cases hz : ζ j
      · rfl
      · exact absurd ⟨j, hz, hj⟩ h
    · rintro h ⟨j, hj, hc⟩
      rw [h j hc] at hj
      exact Bool.false_ne_true hj
  have h := bernProb_compl (markBias w Λ M)
    {ζ : V × Fin M → Bool | (G.hub M).conn (Sum.elim ω ζ) (some x) none}
  rw [hcompl, bernProb_markBias_forall_false w Λ hM] at h
  rw [Setoid.mass_conn]
  linarith

/-- **The soft mass is the conditional mean of the hub mass.** -/
theorem bernExp_markBias_hubMass {E : Type*} (G : Network V E) (w : V → ℝ) (Λ : ℝ) {M : ℕ}
    (hM : M ≠ 0) (ω : E → Bool) :
    bernExp (markBias w Λ M) (fun ζ => ∑ v, w v * G.hubInd M v (Sum.elim ω ζ)) =
      (G.conn ω).softMass w Λ := by
  rw [bernExp_finset_sum, Setoid.softMass_def]
  refine sum_congr rfl fun v _ => ?_
  rw [bernExp_const_mul, ← bernProb_markBias_hub_conn G w Λ hM ω v]
  rfl

/-- **Conditional covariance of joined vertices**: if `x` and `y` are joined in `ω`, the
covariance of their connections to the hub is `e^{-a} (1 - e^{-a})` with `a = Λ w(K_x)`. -/
theorem bernCov_markBias_hubInd_of_conn {E : Type*} (G : Network V E) (w : V → ℝ) (Λ : ℝ)
    {M : ℕ} (hM : M ≠ 0) {ω : E → Bool} {x y : V} (h : G.conn ω x y) :
    bernCov (markBias w Λ M) (fun ζ => G.hubInd M x (Sum.elim ω ζ))
        (fun ζ => G.hubInd M y (Sum.elim ω ζ)) =
      Real.exp (-(Λ * (G.conn ω).mass w {x})) * (1 - Real.exp (-(Λ * (G.conn ω).mass w {x}))) := by
  have hiff : ∀ ζ : V × Fin M → Bool, (G.hub M).conn (Sum.elim ω ζ) (some y) none ↔
      (G.hub M).conn (Sum.elim ω ζ) (some x) none := fun ζ => by
    rw [Network.hub_conn_some_none_iff, Network.hub_conn_some_none_iff]
    exact exists_congr fun j => and_congr_right fun _ => (Network.conn_iff_of_conn G h).symm
  have hfun : (fun ζ => G.hubInd M y (Sum.elim ω ζ)) = fun ζ => G.hubInd M x (Sum.elim ω ζ) := by
    funext ζ
    rw [Network.hubInd_def, Network.hubInd_def]
    by_cases hc : (G.hub M).conn (Sum.elim ω ζ) (some x) none
    · have hc' : (G.hub M).conn (Sum.elim ω ζ) (some y) none := (hiff ζ).2 hc
      rw [Set.indicator_of_mem (show Sum.elim ω ζ ∈
          {ω' : E ⊕ V × Fin M → Bool | (G.hub M).conn ω' (some x) none} from hc),
        Set.indicator_of_mem (show Sum.elim ω ζ ∈
          {ω' : E ⊕ V × Fin M → Bool | (G.hub M).conn ω' (some y) none} from hc')]
    · have hc' : ¬ (G.hub M).conn (Sum.elim ω ζ) (some y) none := fun h' => hc ((hiff ζ).1 h')
      rw [Set.indicator_of_notMem (show Sum.elim ω ζ ∉
          {ω' : E ⊕ V × Fin M → Bool | (G.hub M).conn ω' (some x) none} from hc),
        Set.indicator_of_notMem (show Sum.elim ω ζ ∉
          {ω' : E ⊕ V × Fin M → Bool | (G.hub M).conn ω' (some y) none} from hc')]
  rw [hfun]
  have hprob := bernProb_markBias_hub_conn G w Λ hM ω x
  set A : Set (V × Fin M → Bool) := {ζ | (G.hub M).conn (Sum.elim ω ζ) (some x) none} with hAdef
  have h2 : bernExp (markBias w Λ M) (fun ζ => A.indicator 1 ζ * A.indicator 1 ζ) =
      bernProb (markBias w Λ M) A := by
    have := bernExp_indicator_mul_indicator (markBias w Λ M) A A
    rw [Set.inter_self] at this
    exact this
  have h3 : bernExp (markBias w Λ M) (A.indicator 1) = bernProb (markBias w Λ M) A := rfl
  change bernExp (markBias w Λ M) (fun ζ => A.indicator 1 ζ * A.indicator 1 ζ) -
      bernExp (markBias w Λ M) (A.indicator 1) * bernExp (markBias w Λ M) (A.indicator 1) = _
  rw [h2, h3, hprob]
  ring

/-- **Harris' inequality for the hub**: the connections of two vertices to the hub are positively
correlated, given the network configuration. -/
theorem bernCov_markBias_hubInd_nonneg {E : Type*} (G : Network V E) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {Λ : ℝ} (hΛ : 0 ≤ Λ) (M : ℕ) (ω : E → Bool) (x y : V) :
    0 ≤ bernCov (markBias w Λ M) (fun ζ => G.hubInd M x (Sum.elim ω ζ))
      (fun ζ => G.hubInd M y (Sum.elim ω ζ)) := by
  have hmono : ∀ z : V, Monotone (fun ζ : V × Fin M → Bool => G.hubInd M z (Sum.elim ω ζ)) := by
    intro z ζ ζ' h
    have hup := (G.hub M).isUpperSet_setOf_conn (some z) none
    have hle : Sum.elim ω ζ ≤ Sum.elim ω ζ' := fun s => by
      rcases s with e | j
      exacts [le_rfl, h j]
    exact hup.monotone_indicator_one hle
  exact bernCov_nonneg (isBias_markBias hw hΛ M) (hmono x) (hmono y)

open Classical in
/-- **The conditional variance of the hub mass** is at least `∑_C w(C)² e^{-a_C} (1 - e^{-a_C})`,
`a_C = Λ w(C)`, written as a sum over the pairs of joined vertices. -/
theorem sum_le_bernCov_markBias_hubMass {E : Type*} (G : Network V E) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {Λ : ℝ} (hΛ : 0 ≤ Λ) {M : ℕ} (hM : M ≠ 0) (ω : E → Bool) :
    ∑ x, ∑ y, w x * w y * (if G.conn ω x y then 1 else 0) *
        (Real.exp (-(Λ * (G.conn ω).mass w {x})) *
          (1 - Real.exp (-(Λ * (G.conn ω).mass w {x})))) ≤
      bernCov (markBias w Λ M) (fun ζ => ∑ v, w v * G.hubInd M v (Sum.elim ω ζ))
        (fun ζ => ∑ v, w v * G.hubInd M v (Sum.elim ω ζ)) := by
  rw [bernCov_sum_mul_self (markBias w Λ M) univ w fun v ζ => G.hubInd M v (Sum.elim ω ζ)]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split_ifs with h
  · rw [bernCov_markBias_hubInd_of_conn G w Λ hM h, mul_one]
  · rw [mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (hw x) (hw y)) (bernCov_markBias_hubInd_nonneg G hw hΛ M ω x y)

omit [DecidableEq V] [Fintype V] in
private theorem prod_one_sub_markBias_fiber (w : V → ℝ) (Λ : ℝ) {M : ℕ} (hM : M ≠ 0) (v : V) :
    ∏ i : Fin M, (1 - markBias w Λ M (v, i)) = Real.exp (-(Λ * w v)) := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [markBias_apply, sub_sub_cancel, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Real.exp_natCast_mul]
  congr 1
  field_simp

private theorem bernProb_forall_false_blocks {β : Type*} [Fintype β] [DecidableEq β]
    (p : β → ℝ) : bernProb p {y | ∀ b, y b = false} = ∏ b, (1 - p b) := by
  simpa only [Finset.mem_univ, true_implies] using bernProb_forall_mem_false p univ

/-- **The marks form a Bernoulli product**: the vertex `v ∈ C` is marked with probability
`1 - exp (-Λ w v)`, independently of the others. -/
theorem bernExp_markBias_marksIn (w : V → ℝ) (Λ : ℝ) {M : ℕ} (hM : M ≠ 0) (C : Finset V)
    (F : (V → Bool) → ℝ) :
    bernExp (markBias w Λ M) (fun ζ => F (marksIn C ζ)) =
      bernExp (fun v => 1 - Real.exp (-(if v ∈ C then Λ * w v else 0))) F := by
  have h := bernExp_comp_blocks (markBias w Λ M)
    (fun v y => decide (v ∈ C ∧ ∃ i, y i = true)) F
  have hbias : ∀ v : V,
      bernProb (fun b => markBias w Λ M (v, b))
          {y : Fin M → Bool | decide (v ∈ C ∧ ∃ b, y b = true) = true} =
        1 - Real.exp (-(if v ∈ C then Λ * w v else 0)) := by
    intro v
    by_cases hv : v ∈ C
    · have hset : ({y : Fin M → Bool | decide (v ∈ C ∧ ∃ b, y b = true) = true}) =
          {y | ∀ b, y b = false}ᶜ := by
        ext y
        simp [hv]
      rw [hset, bernProb_compl, bernProb_forall_false_blocks, ite_eq_left hv]
      congr 1
      exact prod_one_sub_markBias_fiber w Λ hM v
    · have hset : ({y : Fin M → Bool | decide (v ∈ C ∧ ∃ b, y b = true) = true}) =
          (Set.univ : Set (Fin M → Bool))ᶜ := by
        ext y
        simp [hv]
      rw [hset, bernProb_compl, bernProb_univ, ite_eq_right hv, neg_zero, Real.exp_zero,
        sub_self]
  exact h.trans (congrArg (fun p => bernExp p F) (funext hbias))

omit [DecidableEq V] [Fintype V] in
private theorem prod_one_sub_markBias_block (w : V → ℝ) (Λ : ℝ) {M : ℕ} (hM : M ≠ 0)
    (C : Finset V) :
    ∏ i ∈ C ×ˢ (univ : Finset (Fin M)), (1 - markBias w Λ M i) =
      Real.exp (-(Λ * ∑ v ∈ C, w v)) := by
  rw [Finset.prod_product]
  refine (Finset.prod_congr rfl fun v _ => prod_one_sub_markBias_fiber w Λ hM v).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]

omit [Fintype V] in
private theorem marksIn_eq_decide_of_unique {M : ℕ} (C : Finset V) (ζ : V × Fin M → Bool)
    (j : V × Fin M) (hjC : j.1 ∈ C) (hj : ζ j = true)
    (hu : ∀ j' : V × Fin M, j'.1 ∈ C → ζ j' = true → j' = j) :
    marksIn C ζ = fun u => decide (u = j.1) := by
  funext u
  by_cases h : u = j.1
  · subst h
    have hp : j.1 ∈ C ∧ ∃ i, ζ (j.1, i) = true := ⟨hjC, j.2, hj⟩
    simp only [marksIn]
    rw [decide_eq_true hp]
    simp
  · have hn : ¬ (u ∈ C ∧ ∃ i, ζ (u, i) = true) := fun ⟨huC, i, hi⟩ =>
      h (congrArg Prod.fst (hu (u, i) huC hi))
    simp only [marksIn]
    rw [decide_eq_false hn, decide_eq_false h]

open Classical in
/-- **One open hub edge**: exactly one hub edge at `C` is open, at a vertex `v` whose single mark
has the property `F`, with probability `e^{-Λ w(C)} ∑_{v ∈ C, F v} M (e^{Λ w v / M} - 1)`. -/
theorem bernProb_markBias_oneOpenAt (w : V → ℝ) (Λ : ℝ) {M : ℕ} (hM : M ≠ 0) (C : Finset V)
    (F : (V → Bool) → Prop) :
    bernProb (markBias w Λ M) {ζ | OneOpenAt C ζ ∧ F (marksIn C ζ)} =
      Real.exp (-(Λ * ∑ v ∈ C, w v)) * ∑ v ∈ C, M * (Real.exp (Λ * w v / M) - 1) *
        (if F fun u => decide (u = v) then 1 else 0) := by
  have key : ∀ ζ : V × Fin M → Bool,
      (if OneOpenAt C ζ ∧ F (marksIn C ζ) then (1 : ℝ) else 0) =
        ∑ j ∈ C ×ˢ (univ : Finset (Fin M)),
          (if F (fun u => decide (u = j.1)) then (1 : ℝ) else 0) *
            (if ζ j = true ∧ ∀ i ∈ C ×ˢ (univ : Finset (Fin M)), i ≠ j → ζ i = false then 1
              else 0) := by
    intro ζ
    by_cases h : OneOpenAt C ζ ∧ F (marksIn C ζ)
    · rw [ite_eq_left h]
      obtain ⟨⟨j0, hj0C, hj0, hu⟩, hF⟩ := h
      rw [marksIn_eq_decide_of_unique C ζ j0 hj0C hj0 hu] at hF
      have hA : ζ j0 = true ∧ ∀ i ∈ C ×ˢ (univ : Finset (Fin M)), i ≠ j0 → ζ i = false :=
        ⟨hj0, fun i hi hne => by
          cases hz : ζ i
          · rfl
          · exact absurd (hu i (Finset.mem_product.1 hi).1 hz) hne⟩
      rw [Finset.sum_eq_single j0]
      · rw [ite_eq_left hF, ite_eq_left hA, mul_one]
      · intro j hjJ hne
        have hnot : ¬ (ζ j = true ∧ ∀ i ∈ C ×ˢ (univ : Finset (Fin M)), i ≠ j → ζ i = false) :=
          fun hc => hne (hu j (Finset.mem_product.1 hjJ).1 hc.1)
        rw [ite_eq_right hnot, mul_zero]
      · intro hn
        exact absurd (Finset.mem_product.2 ⟨hj0C, Finset.mem_univ _⟩) hn
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro j hjJ
      have hterm : ¬ (F (fun u => decide (u = j.1)) ∧ ζ j = true ∧
          ∀ i ∈ C ×ˢ (univ : Finset (Fin M)), i ≠ j → ζ i = false) := by
        rintro ⟨hF, hj, hA⟩
        apply h
        have hu : ∀ j' : V × Fin M, j'.1 ∈ C → ζ j' = true → j' = j := by
          intro j' hj'C hj'
          by_contra hne
          have h0 := hA j' (Finset.mem_product.2 ⟨hj'C, Finset.mem_univ _⟩) hne
          exact absurd (h0.symm.trans hj') Bool.false_ne_true
        refine ⟨⟨j, (Finset.mem_product.1 hjJ).1, hj, hu⟩, ?_⟩
        rw [marksIn_eq_decide_of_unique C ζ j (Finset.mem_product.1 hjJ).1 hj hu]
        exact hF
      by_cases hF : F (fun u => decide (u = j.1))
      · have hn : ¬ (ζ j = true ∧ ∀ i ∈ C ×ˢ (univ : Finset (Fin M)), i ≠ j → ζ i = false) :=
          fun hc => hterm ⟨hF, hc⟩
        rw [ite_eq_left hF, ite_eq_right hn, mul_zero]
      · rw [ite_eq_right hF, zero_mul]
  have hset : bernProb (markBias w Λ M) {ζ | OneOpenAt C ζ ∧ F (marksIn C ζ)} =
      bernExp (markBias w Λ M)
        (fun ζ => if OneOpenAt C ζ ∧ F (marksIn C ζ) then (1 : ℝ) else 0) :=
    (bernExp_ite_one (markBias w Λ M) (fun ζ => OneOpenAt C ζ ∧ F (marksIn C ζ))).symm
  have hprod : ∀ j ∈ C ×ˢ (univ : Finset (Fin M)), markBias w Λ M j *
      ∏ i ∈ (C ×ˢ (univ : Finset (Fin M))).erase j, (1 - markBias w Λ M i) =
        Real.exp (-(Λ * ∑ v ∈ C, w v)) * (Real.exp (Λ * w j.1 / M) - 1) := by
    intro j hj
    have h1 : (1 - markBias w Λ M j) * ∏ i ∈ (C ×ˢ (univ : Finset (Fin M))).erase j,
        (1 - markBias w Λ M i) = ∏ i ∈ C ×ˢ (univ : Finset (Fin M)), (1 - markBias w Λ M i) :=
      Finset.mul_prod_erase _ (fun i => 1 - markBias w Λ M i) hj
    rw [prod_one_sub_markBias_block w Λ hM C] at h1
    have hq : 1 - markBias w Λ M j = Real.exp (-(Λ * w j.1 / M)) := by
      rw [markBias_apply, sub_sub_cancel]
    have hexp : Real.exp (-(Λ * w j.1 / M)) * Real.exp (Λ * w j.1 / M) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hq] at h1
    rw [markBias_apply]
    linear_combination (Real.exp (Λ * w j.1 / M) - 1) * h1 -
      (∏ i ∈ (C ×ˢ (univ : Finset (Fin M))).erase j, (1 - markBias w Λ M i)) * hexp
  have hterm : ∀ j ∈ C ×ˢ (univ : Finset (Fin M)),
      bernExp (markBias w Λ M) (fun ζ => (if F (fun u => decide (u = j.1)) then (1 : ℝ) else 0) *
        (if ζ j = true ∧ ∀ i ∈ C ×ˢ (univ : Finset (Fin M)), i ≠ j → ζ i = false then 1
          else 0)) =
      (if F (fun u => decide (u = j.1)) then (1 : ℝ) else 0) *
        (Real.exp (-(Λ * ∑ v ∈ C, w v)) * (Real.exp (Λ * w j.1 / M) - 1)) := by
    intro j hj
    rw [bernExp_const_mul, bernExp_ite_one, bernProb_eq_true_and_forall_ne, hprod j hj]
  rw [hset, bernExp_congr (markBias w Λ M) key, bernExp_finset_sum,
    Finset.sum_congr rfl hterm]
  generalize Real.exp (-(Λ * ∑ v ∈ C, w v)) = P
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hconst : ∀ y : Fin M,
      (if F (fun u => decide (u = (v, y).1)) then (1 : ℝ) else 0) *
          (P * (Real.exp (Λ * w (v, y).1 / M) - 1)) =
        (if F (fun u => decide (u = v)) then (1 : ℝ) else 0) *
          (P * (Real.exp (Λ * w v / M) - 1)) := fun y => rfl
  rw [Finset.sum_congr rfl fun y _ => hconst y, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end Marks

end Percolation
