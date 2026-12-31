/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.LocalTriple
public import Percolation.Undecidability.Pair.SiteTrigger.TreeEnergy

/-!
# Adaptive exploration at the marks

Queries follow each known mark cluster until exhaustion or a stopping test. We control the
probability cost of suppressing large queries and bound the phase energy by the local triple
estimate. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteTrigger

variable {m : ℕ} {T V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (pt : PortTriple m T) (G : Network V E) (f : T → V) (p : E → ℝ) (τ : ℝ)

/-- Known open configuration on `S`: `true` on `{e ∈ S | v e = true}`, `false` elsewhere. -/
def knownOpen (S : Finset E) (v : E → Bool) : E → Bool :=
  fun e => decide (e ∈ S ∧ v e = true)

/-- Abort condition at `(S, v, largeSum)`. -/
def Aborted (S : Finset E) (v : E → Bool) (largeSum : ℝ) : Prop :=
  (1 / 4 : ℝ) < ∑ i : Fin m, guardMean pt G f p S v i ∨
  τ ^ 2 / 8 < ∑ i : Fin m, splitMean pt G f p S v i ∨
  (1 / 4 : ℝ) ≤ largeSum

open scoped Classical in
/-- Unqueried candidate edges touching the known open cluster of `B_i`. -/
noncomputable def candEdges (S : Finset E) (v : E → Bool) (i : Fin m) : Finset E :=
  (univ \ S).filter fun e =>
    ¬Disjoint (G.members e) (G.cluster (knownOpen S v) {f (pt.B i)})

/-- Adding a fresh query decreases the number of unexamined edges. -/
theorem card_sub_insert_lt {E : Type*} [Fintype E] [DecidableEq E]
    {S : Finset E} {e : E} (he : e ∉ S) :
    Fintype.card E - (insert e S).card < Fintype.card E - S.card := by
  have hle : (insert e S).card ≤ Fintype.card E := card_le_univ _
  rw [card_insert_of_notMem he] at hle ⊢
  omega

/-- A candidate edge has not yet been queried. -/
theorem notMem_of_mem_candEdges {S : Finset E} {v : E → Bool} {i : Fin m} {e : E}
    (he : e ∈ candEdges pt G f S v i) : e ∉ S := by
  classical
  unfold candEdges at he
  exact (mem_sdiff.1 (mem_filter.1 he).1).2

/-- Each candidate meets the known cluster of its mark. -/
theorem not_disjoint_of_mem_candEdges {S : Finset E} {v : E → Bool} {i : Fin m} {e : E}
    (he : e ∈ candEdges pt G f S v i) :
    ¬Disjoint (G.members e) (G.cluster (knownOpen S v) {f (pt.B i)}) := by
  classical
  unfold candEdges at he
  exact (mem_filter.1 he).2

open scoped Classical in
/-- The finite exploration tree `exploreTreeAux` starting from `(S, v, phase, largeSum)`
-/
noncomputable def exploreTreeAux (S : Finset E) (v : E → Bool) (phase : ℕ) (largeSum : ℝ) :
    ExpTree E (Fin m) :=
  if hstop : Aborted pt G f p τ S v largeSum ∨ m ≤ phase then
    .leaf
  else
    let i : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    let cand := candEdges pt G f S v i
    if hne : cand.Nonempty then
      let e := hne.choose
      have he_not : e ∉ S := notMem_of_mem_candEdges pt G f hne.choose_spec
      have _hdec : Fintype.card E - (insert e S).card < Fintype.card E - S.card :=
        card_sub_insert_lt he_not
      if 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i then
        .large e i
          (exploreTreeAux (insert e S) (Function.update v e false) phase (largeSum + p e))
          (exploreTreeAux (insert e S) (Function.update v e true) phase (largeSum + p e))
      else
        .ord e
          (exploreTreeAux (insert e S) (Function.update v e false) phase largeSum)
          (exploreTreeAux (insert e S) (Function.update v e true) phase largeSum)
    else
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      exploreTreeAux S v (phase + 1) largeSum
termination_by (Fintype.card E - S.card, m - phase)

/-- Root of the exploration after revealing all deterministic coordinates.
-/
noncomputable def exploreTree : ExpTree E (Fin m) :=
  exploreTreeAux pt G f p τ (detSet p) (detVal p) 0 0

/-- Every `exploreTreeAux` is valid from `S`. -/
theorem exploreTreeAux_valid (S : Finset E) (v : E → Bool) (phase : ℕ) (largeSum : ℝ) :
    (exploreTreeAux pt G f p τ S v phase largeSum).Valid S := by
  classical
  unfold exploreTreeAux
  by_cases hstop : Aborted pt G f p τ S v largeSum ∨ m ≤ phase
  · rw [dite_eq_left hstop]; trivial
  · rw [dite_eq_right hstop]
    dsimp only
    set i : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    by_cases hne : (candEdges pt G f S v i).Nonempty
    · rw [dite_eq_left hne]
      have he_not : hne.choose ∉ S := notMem_of_mem_candEdges pt G f hne.choose_spec
      have _hdec := card_sub_insert_lt he_not
      split_ifs
      · exact ⟨he_not, exploreTreeAux_valid _ _ _ _, exploreTreeAux_valid _ _ _ _⟩
      · exact ⟨he_not, exploreTreeAux_valid _ _ _ _, exploreTreeAux_valid _ _ _ _⟩
    · rw [dite_eq_right hne]
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      exact exploreTreeAux_valid S v (phase + 1) largeSum
termination_by (Fintype.card E - S.card, m - phase)

/-- The exploration never queries an edge twice. -/
theorem exploreTree_valid : (exploreTree pt G f p τ).Valid (detSet p) :=
  exploreTreeAux_valid pt G f p τ (detSet p) (detVal p) 0 0

/-! ### Density bound (`LargeProdGe p (1/3) 1`) -/

omit [Fintype V] [DecidableEq V] in
/-- At every large query (`¬Aborted` and `m_{i, 1} ≥ 1 - 2 τ`), `p e < 1 / 3` and `Δ m_i ≥ 1 / 2`.
-/
theorem large_query_bounds {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    {S : Finset E} {v : E → Bool} {largeSum : ℝ} (hnab : ¬Aborted pt G f p τ S v largeSum)
    {e : E} (he : e ∉ S) {i : Fin m}
    (hlarge : 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i) :
    p e < 1 / 3 ∧
      1 / 2 ≤ guardMean pt G f p (insert e S) (Function.update v e true) i -
        guardMean pt G f p (insert e S) (Function.update v e false) i := by
  have hsum : ∑ j : Fin m, guardMean pt G f p S v j ≤ 1 / 4 :=
    not_lt.1 fun h => hnab (.inl h)
  have hmi_nn : ∀ j : Fin m, 0 ≤ guardMean pt G f p S v j := fun j => by
    rw [guardMean, condOn_eq_bernExp_condBias]
    exact bernExp_nonneg (isBias_condBias hp S v) fun _ => by
      unfold indGuard indTripleGuard; split_ifs <;> norm_num
  have hmi_le : guardMean pt G f p S v i ≤ 1 / 4 :=
    (single_le_sum (fun j _ => hmi_nn j) (mem_univ i)).trans hsum
  have hsplit := ExpTree.condOn_split_update p he (indGuard pt G f i) v
  have hm0_nn : 0 ≤ guardMean pt G f p (insert e S) (Function.update v e false) i := by
    rw [guardMean, condOn_eq_bernExp_condBias]
    exact bernExp_nonneg (isBias_condBias hp _ _) fun _ => by
      unfold indGuard indTripleGuard; split_ifs <;> norm_num
  have hpe_mul : p e * (1 - 2 * τ) ≤ guardMean pt G f p S v i := by
    have h1 : p e * (1 - 2 * τ) ≤
      p e * guardMean pt G f p (insert e S) (Function.update v e true) i :=
      mul_le_mul_of_nonneg_left hlarge (hp e).1
    have h2 : 0 ≤ (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) i :=
      mul_nonneg (sub_nonneg.2 (hp e).2) hm0_nn
    change guardMean pt G f p S v i =
      p e * guardMean pt G f p (insert e S) (Function.update v e true) i +
        (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) i at hsplit
    linarith
  have hpe_lt : p e < 1 / 3 := by nlinarith
  have hm0_le : guardMean pt G f p (insert e S) (Function.update v e false) i ≤
      guardMean pt G f p S v i := by
    have hmono : Monotone (indGuard pt G f i) := fun ω₁ ω₂ hω => by
      unfold indGuard indTripleGuard
      by_cases h : G.conn ω₁ (f (pt.B i)) (f (pt.A i))
      · rw [ite_eq_left h, ite_eq_left (G.conn_mono hω h)]
      · rw [ite_eq_right h]; split_ifs <;> norm_num
    have hle : Function.update v e false ≤ Function.update v e true := fun j => by
      by_cases hj : j = e
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    have h01 := monotone_condOn hp (insert e S) hmono hle
    change guardMean pt G f p (insert e S) (Function.update v e false) i ≤
      guardMean pt G f p (insert e S) (Function.update v e true) i at h01
    change guardMean pt G f p S v i =
      p e * guardMean pt G f p (insert e S) (Function.update v e true) i +
        (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) i at hsplit
    have := mul_le_mul_of_nonneg_left h01 (hp e).1
    linarith
  exact ⟨hpe_lt, by linarith⟩

/-- **Density bound (`LargeProdGe p (1/3) 1`)**: along every suppressed branch of `exploreTree`,
the product of miss probabilities along suppressed branches is at least `1 / 3`.
-/
theorem exploreTreeAux_largeProdGe {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    (S : Finset E) (v : E → Bool) (phase : ℕ) (largeSum acc : ℝ)
    (hls0 : 0 ≤ largeSum) (hacc : 1 - largeSum ≤ acc) (hls : largeSum < 1 / 4 + 1 / 3) :
    ExpTree.LargeProdGe p (1 / 3) acc (exploreTreeAux pt G f p τ S v phase largeSum) := by
  classical
  unfold exploreTreeAux
  by_cases hstop : Aborted pt G f p τ S v largeSum ∨ m ≤ phase
  · rw [dite_eq_left hstop]; dsimp [ExpTree.LargeProdGe]; linarith
  · rw [dite_eq_right hstop]; dsimp only
    set i : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    by_cases hne : (candEdges pt G f S v i).Nonempty
    · rw [dite_eq_left hne]
      have he_not : hne.choose ∉ S := notMem_of_mem_candEdges pt G f hne.choose_spec
      have _hdec := card_sub_insert_lt he_not
      by_cases hlarge : 1 - 2 * τ ≤
          guardMean pt G f p (insert hne.choose S) (Function.update v hne.choose true) i
      · rw [ite_eq_left hlarge]
        have hnab : ¬Aborted pt G f p τ S v largeSum := fun h => hstop (.inl h)
        have hls_lt : largeSum < 1 / 4 := not_le.1 fun h => hnab (.inr (.inr h))
        have hpe_lt := (large_query_bounds pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          hnab he_not hlarge).1
        dsimp [ExpTree.LargeProdGe]
        have hacc' : 1 - (largeSum + p hne.choose) ≤ acc * (1 - p hne.choose) := by
          have h1 : (1 - largeSum) * (1 - p hne.choose) ≤ acc * (1 - p hne.choose) :=
            mul_le_mul_of_nonneg_right hacc (sub_nonneg.2 (hp _).2)
          have h2 : 0 ≤ largeSum * p hne.choose := mul_nonneg hls0 (hp _).1
          linarith
        exact exploreTreeAux_largeProdGe (hp := hp) (hτ0 := hτ0) (hτ := hτ) _ _ _ _ _
          (add_nonneg hls0 (hp _).1) hacc' (by linarith)
      · rw [ite_eq_right hlarge]
        exact ⟨exploreTreeAux_largeProdGe (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          _ _ _ _ _ hls0 hacc hls,
          exploreTreeAux_largeProdGe (hp := hp) (hτ0 := hτ0) (hτ := hτ) _ _ _ _ _ hls0 hacc hls⟩
    · rw [dite_eq_right hne]
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      exact exploreTreeAux_largeProdGe (hp := hp) (hτ0 := hτ0) (hτ := hτ) S v (phase + 1) largeSum
        acc hls0 hacc hls
termination_by (Fintype.card E - S.card, m - phase)

/-- The product of suppressed miss probabilities is at least one third. -/
theorem exploreTree_largeProdGe {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32} :
    ExpTree.LargeProdGe p (1 / 3) 1 (exploreTree pt G f p τ) :=
  exploreTreeAux_largeProdGe pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
    (detSet p) (detVal p) 0 0 1 le_rfl (by norm_num) (by norm_num)

/-! ### Bias updates and monotonicity on `exploreTreeAux` -/

omit [Fintype E] in
/-- Conditioning on a negative answer sets the queried bias to zero. -/
theorem condBias_insert_false_self (S : Finset E) (v : E → Bool) (e : E) :
    condBias p (insert e S) (Function.update v e false) e = 0 := by
  simp [condBias]

omit [Fintype E] in
/-- Changing the pinned bias to one gives the positive branch. -/
theorem condBias_update_one {S : Finset E} (v : E → Bool) {e : E} :
    Function.update (condBias p (insert e S) (Function.update v e false)) e 1 =
      condBias p (insert e S) (Function.update v e true) := by
  funext x
  by_cases hxe : x = e
  · subst hxe; simp [condBias]
  · simp [condBias, hxe]

omit [Fintype E] in
/-- Restoring a fresh coordinate's original bias undoes the conditioning there. -/
theorem condBias_update_p {S : Finset E} (v : E → Bool) {e : E} (he : e ∉ S) :
    Function.update (condBias p (insert e S) (Function.update v e false)) e (p e) =
      condBias p S v := by
  funext x
  by_cases hxe : x = e
  · subst hxe; simp [condBias, he]
  · simp [condBias, hxe]

/-- Every configuration in the support of `condBias p (insert e S) (update v e false)` dominates
`knownOpen S v`. -/
theorem knownOpen_le_of_bernWeight_condBias_ne_zero {S : Finset E} {v : E → Bool} {e : E}
    (he : e ∉ S) {ω : E → Bool}
    (hw : bernWeight (condBias p (insert e S) (Function.update v e false)) ω ≠ 0) :
    knownOpen S v ≤ ω := by
  intro x
  unfold knownOpen
  by_cases hx : x ∈ S ∧ v x = true
  · rw [decide_eq_true hx]
    have hxe : x ≠ e := fun hEq => he (hEq ▸ hx.1)
    have hpin := (bernWeight_ne_zero_iff.mp hw x).2
    exact le_of_eq (hpin (by simp [condBias, hx.1, hx.2, hxe])).symm
  · rw [decide_eq_false hx]; exact Bool.false_le _

open scoped Classical in
/-- Sum of `λ p(1-p) (Δ R_i)²` over ordinary queries made while exploring port `i`. -/
noncomputable def phaseOrdEnergyR (S : Finset E) (v : E → Bool) (phase : ℕ) (largeSum : ℝ) : ℝ :=
  if hstop : Aborted pt G f p τ S v largeSum ∨ m ≤ phase then 0
  else
    let i : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    let cand := candEdges pt G f S v i
    if hne : cand.Nonempty then
      let e := hne.choose
      have he_not : e ∉ S := notMem_of_mem_candEdges pt G f hne.choose_spec
      have _hdec := card_sub_insert_lt he_not
      let hiE := phaseOrdEnergyR (insert e S) (Function.update v e true) phase
        (if 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i
          then largeSum + p e else largeSum)
      let loE := phaseOrdEnergyR (insert e S) (Function.update v e false) phase
        (if 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i
          then largeSum + p e else largeSum)
      if 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i then
        p e * hiE + (1 - p e) * loE
      else
        let dR := condOn p (insert e S) (indSome pt G f i) (Function.update v e true) -
          condOn p (insert e S) (indSome pt G f i) (Function.update v e false)
        p e * (1 - p e) * dR ^ 2 + p e * hiE + (1 - p e) * loE
    else
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      phaseOrdEnergyR S v (phase + 1) largeSum
termination_by (Fintype.card E - S.card, m - phase)

/-- Weighted squared jump of a conditional observable at a single query. -/
noncomputable def queryEnergy (p : E → ℝ) (S : Finset E) (v : E → Bool) (e : E)
    (a : (E → Bool) → ℝ) : ℝ :=
  p e * (1 - p e) * (condOn p (insert e S) a (Function.update v e true) -
    condOn p (insert e S) a (Function.update v e false)) ^ 2

/-- Any individual query energy is bounded by the sum over the ports. -/
theorem queryEnergy_le_sum {hp : IsBias p} (S : Finset E) (v : E → Bool) (e : E)
    (a : Fin m → (E → Bool) → ℝ) (i : Fin m) :
    queryEnergy p S v e (a i) ≤ ∑ j, queryEnergy p S v e (a j) :=
  single_le_sum (f := fun j => queryEnergy p S v e (a j))
    (fun _ _ => mul_nonneg (mul_nonneg (hp e).1 (sub_nonneg.mpr (hp e).2)) (sq_nonneg _))
    (mem_univ i)

private theorem phase_step_le {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    {S : Finset E} {v : E → Bool} {e : E} {i : Fin m} {largeSum : ℝ}
    (hnab : ¬Aborted pt G f p τ S v largeSum) (he : e ∈ candEdges pt G f S v i)
    (hlarge : ¬1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i) :
    queryEnergy p S v e (indSome pt G f i) ≤
      8 / τ ^ 2 * ((∑ j, queryEnergy p S v e (indPure2 pt G f j)) +
        ∑ j, queryEnergy p S v e (indPure3 pt G f j)) +
      4 / τ ^ 2 * ∑ j, queryEnergy p S v e (fun ω => indSome pt G f j ω - indGuard pt G f j ω) := by
  have he_not := notMem_of_mem_candEdges pt G f he
  have hsplit_le : splitMean pt G f p S v i ≤ τ ^ 2 / 8 := by
    have htot : ∑ j : Fin m, splitMean pt G f p S v j ≤ τ ^ 2 / 8 :=
      not_lt.1 fun h => hnab (.inr (.inl h))
    refine (single_le_sum (fun j _ => ?_) (mem_univ i)).trans htot
    rw [splitMean, condOn_eq_bernExp_condBias]
    exact bernExp_nonneg (isBias_condBias hp S v) fun _ => by
      unfold indSplit indTripleSplit; split_ifs <;> norm_num
  have hord : guardMean pt G f p (insert e S) (Function.update v e true) i < 1 - 2 * τ :=
    lt_of_not_ge hlarge
  set p0 := condBias p (insert e S) (Function.update v e false)
  have hp0 : IsBias p0 := isBias_condBias hp _ _
  have hp0e : p0 e = 0 := condBias_insert_false_self p S v e
  have hmeet : ∀ ω, bernWeight p0 ω ≠ 0 →
      ¬Disjoint (G.members e) (G.cluster ω {f (pt.B i)}) := by
    intro ω hw
    have hle := knownOpen_le_of_bernWeight_condBias_ne_zero p he_not hw
    have hcand := (mem_filter.1 he).2
    exact fun hd => hcand (Disjoint.mono_right (G.cluster_mono hle _) hd)
  have hloc := localTriple_delta_R_sq_le_base G hp0 hp0e (hp e).1 (hp e).2 hτ0 hτ
    (f (pt.B i)) (f (pt.A i)) (f (pt.C i)) hmeet
    (by rwa [condBias_update_one, ← condOn_eq_bernExp_condBias])
    (by rwa [condBias_update_p p v he_not, ← condOn_eq_bernExp_condBias])
  dsimp only at hloc
  simp only [p0, condBias_update_one, ← condOn_eq_bernExp_condBias] at hloc
  have hstep := mul_le_mul_of_nonneg_left hloc
    (mul_nonneg (hp e).1 (sub_nonneg.mpr (hp e).2))
  rw [mul_add, mul_left_comm _ (8 / τ ^ 2), mul_left_comm _ (4 / τ ^ 2),
    mul_add (p e * (1 - p e))] at hstep
  refine hstep.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · exact queryEnergy_le_sum p (hp := hp) S v e (indPure2 pt G f) i
  · exact queryEnergy_le_sum p (hp := hp) S v e (indPure3 pt G f) i
  · exact queryEnergy_le_sum p (hp := hp) S v e
      (fun j ω => indSome pt G f j ω - indGuard pt G f j ω) i

/-- **Pointwise tree bound**: `phaseOrdEnergyR` is bounded by the summed ordinary
energies of `X_{2, i}`, `X_{3, i}`, and `R_i - G_i`. -/
theorem phaseOrdEnergyR_le_sum_ordEnergy {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    (S : Finset E) (v : E → Bool) (phase : ℕ) (largeSum : ℝ) :
    let t := exploreTreeAux pt G f p τ S v phase largeSum
    phaseOrdEnergyR pt G f p τ S v phase largeSum ≤
      (8 / τ ^ 2) * ∑ i : Fin m,
        (ExpTree.ordEnergy p (fun S' v' => condOn p S' (indPure2 pt G f i) v') S v t +
         ExpTree.ordEnergy p (fun S' v' => condOn p S' (indPure3 pt G f i) v') S v t) +
      (4 / τ ^ 2) * ∑ i : Fin m,
        ExpTree.ordEnergy p
          (fun S' v' => condOn p S' (fun ω => indSome pt G f i ω - indGuard pt G f i ω) v')
          S v t := by
  classical
  dsimp only
  unfold phaseOrdEnergyR exploreTreeAux
  by_cases hstop : Aborted pt G f p τ S v largeSum ∨ m ≤ phase
  · rw [dite_eq_left hstop, dite_eq_left hstop]; simp [ExpTree.ordEnergy]
  · rw [dite_eq_right hstop, dite_eq_right hstop]; dsimp only
    set i : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    by_cases hne : (candEdges pt G f S v i).Nonempty
    · rw [dite_eq_left hne, dite_eq_left hne]
      set e := hne.choose
      have he_not : e ∉ S := notMem_of_mem_candEdges pt G f hne.choose_spec
      have _hdec := card_sub_insert_lt he_not
      by_cases hlarge : 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i
      · simp only [ite_eq_left hlarge]
        have hhi := phaseOrdEnergyR_le_sum_ordEnergy (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (Function.update v e true) phase (largeSum + p e)
        have hlo := phaseOrdEnergyR_le_sum_ordEnergy (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (Function.update v e false) phase (largeSum + p e)
        simp only [ExpTree.ordEnergy, mul_add, sum_add_distrib, ← mul_sum]
        have m1 := mul_le_mul_of_nonneg_left hhi (hp e).1
        have m0 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
        simp only [sum_add_distrib, mul_add] at m1 m0
        exact (add_le_add m1 m0).trans_eq (by ring)
      · simp only [ite_eq_right hlarge]
        have hnab : ¬Aborted pt G f p τ S v largeSum := fun h => hstop (.inl h)
        have hstep_comb := phase_step_le pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ) hnab
          hne.choose_spec hlarge
        unfold queryEnergy at hstep_comb
        have hhi := phaseOrdEnergyR_le_sum_ordEnergy (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (Function.update v e true) phase largeSum
        have hlo := phaseOrdEnergyR_le_sum_ordEnergy (hp := hp) (hτ0 := hτ0) (hτ := hτ)
          (insert e S) (Function.update v e false) phase largeSum
        simp only [ExpTree.ordEnergy, mul_add, sum_add_distrib, ← mul_sum]
        have mhi := mul_le_mul_of_nonneg_left hhi (hp e).1
        have mlo := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
        simp only [sum_add_distrib] at mhi mlo
        calc _ ≤ _ + _ + _ := add_le_add (add_le_add hstep_comb mhi) mlo
          _ = _ := by simp only [← mul_sum]; ring
    · rw [dite_eq_right hne, dite_eq_right hne]
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      exact phaseOrdEnergyR_le_sum_ordEnergy (hp := hp) (hτ0 := hτ0) (hτ := hτ) S v (phase + 1)
        largeSum
termination_by (Fintype.card E - S.card, m - phase)

end Percolation.SiteTrigger
