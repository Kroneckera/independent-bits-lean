/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.ExploreTree
public import Percolation.Undecidability.Pair.SiteTrigger.GuardProduct
public import Percolation.Undecidability.Pair.SiteTrigger.PairTests

/-!
# Guard energy on ordinary queries

The union of mark hits controls the guard union. Combining the covariance cost of the miss
product and the phase energy bounds the ordinary energy of each guard. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset PosetLaws.Laws
open scoped Percolation.Partitions

namespace Percolation.SiteTrigger

variable {m : ℕ} {T V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (pt : PortTriple m T) (G : Network V E) (f : T → V) (p : E → ℝ) (τ : ℝ)

private theorem hitUnion_step_le {hp : IsBias p} {S : Finset E} {v : E → Bool}
    {e : E} {i : Fin m} (he : e ∈ candEdges pt G f S v i) :
    queryEnergy p S v e (indJ' pt G f) ≤ 2 * queryEnergy p S v e (indSome pt G f i) +
      2 * ∑ j, queryEnergy p S v e (fun ω => indHit pt G f j ω - indSome pt G f j ω) := by
  classical
  have he_not := notMem_of_mem_candEdges pt G f he
  set p0 := condBias p (insert e S) (Function.update v e false)
  have hp0 : IsBias p0 := isBias_condBias hp _ _
  have hdJ'_nn : 0 ≤ condOn p (insert e S) (indJ' pt G f) (Function.update v e true) -
      condOn p (insert e S) (indJ' pt G f) (Function.update v e false) := by
    have hmono : Monotone (indJ' pt G f) := fun ω₁ ω₂ hω => by
      unfold indJ'
      by_cases h : ∃ j : Fin m, G.conn ω₁ (f (pt.B j)) (f (pt.A j)) ∨
          ∃ k : Fin m, k ≠ j ∧ G.conn ω₁ (f (pt.B j)) (f (pt.B k))
      · rw [ite_eq_left h, ite_eq_left ?_]
        obtain ⟨j, hBA | ⟨k, hkj, hBB⟩⟩ := h
        · exact ⟨j, .inl (G.conn_mono hω hBA)⟩
        · exact ⟨j, .inr ⟨k, hkj, G.conn_mono hω hBB⟩⟩
      · rw [ite_eq_right h]; split_ifs <;> norm_num
    have hle : Function.update v e false ≤ Function.update v e true := fun x => by
      by_cases hx : x = e
      · subst hx; simp
      · simp [Function.update_of_ne hx]
    exact sub_nonneg.2 (monotone_condOn hp (insert e S) hmono hle)
  have hdJ'_le : condOn p (insert e S) (indJ' pt G f) (Function.update v e true) -
      condOn p (insert e S) (indJ' pt G f) (Function.update v e false) ≤
      condOn p (insert e S) (indHit pt G f i) (Function.update v e true) -
      condOn p (insert e S) (indHit pt G f i) (Function.update v e false) := by
    rw [condOn_eq_bernExp_condBias, condOn_eq_bernExp_condBias,
      condOn_eq_bernExp_condBias, condOn_eq_bernExp_condBias,
      ← condBias_update_one p v, bernExp_open_branch p0 e, bernExp_open_branch p0 e,
      ← bernExp_sub, ← bernExp_sub]
    rw [bernExp, bernExp]
    refine sum_le_sum fun ω _ => ?_
    by_cases hw : bernWeight p0 ω = 0
    · simp [hw]
    · refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hp0 ω)
      have hle := knownOpen_le_of_bernWeight_condBias_ne_zero p he_not hw
      have hcand := (mem_filter.1 he).2
      have hmeet : ¬Disjoint (G.members e) (G.cluster ω {f (pt.B i)}) :=
        fun hd => hcand (Disjoint.mono_right (G.cluster_mono hle _) hd)
      exact delta_J'_le_delta_I G (fun j => f (pt.B j)) (fun j => f (pt.A j)) i hmeet
  have hsq_step : (condOn p (insert e S) (indJ' pt G f) (Function.update v e true) -
      condOn p (insert e S) (indJ' pt G f) (Function.update v e false)) ^ 2 ≤
      2 * (condOn p (insert e S) (indSome pt G f i) (Function.update v e true) -
        condOn p (insert e S) (indSome pt G f i) (Function.update v e false)) ^ 2 +
      2 * (condOn p (insert e S) (fun ω => indHit pt G f i ω - indSome pt G f i ω)
          (Function.update v e true) -
        condOn p (insert e S) (fun ω => indHit pt G f i ω - indSome pt G f i ω)
          (Function.update v e false)) ^ 2 := by
    have h1 : (condOn p (insert e S) (indJ' pt G f) (Function.update v e true) -
        condOn p (insert e S) (indJ' pt G f) (Function.update v e false)) ^ 2 ≤
        (condOn p (insert e S) (indHit pt G f i) (Function.update v e true) -
        condOn p (insert e S) (indHit pt G f i) (Function.update v e false)) ^ 2 :=
      pow_le_pow_left₀ hdJ'_nn hdJ'_le 2
    have hlin : condOn p (insert e S) (indHit pt G f i) (Function.update v e true) -
        condOn p (insert e S) (indHit pt G f i) (Function.update v e false) =
        (condOn p (insert e S) (indSome pt G f i) (Function.update v e true) -
          condOn p (insert e S) (indSome pt G f i) (Function.update v e false)) +
        (condOn p (insert e S) (fun ω => indHit pt G f i ω - indSome pt G f i ω)
            (Function.update v e true) -
          condOn p (insert e S) (fun ω => indHit pt G f i ω - indSome pt G f i ω)
            (Function.update v e false)) := by
      simp only [condOn_eq_bernExp_condBias, bernExp_sub]; ring
    rw [hlin] at h1
    refine h1.trans ?_
    exact (show ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 from
      fun a b => by linear_combination sq_nonneg (a - b)) _ _
  have hw := mul_nonneg (hp e).1 (sub_nonneg.mpr (hp e).2)
  have hstep := mul_le_mul_of_nonneg_left hsq_step hw
  rw [mul_add, mul_left_comm _ (2 : ℝ), mul_left_comm (p e * (1 - p e)) 2] at hstep
  exact hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (queryEnergy_le_sum p (hp := hp) S v e
      (fun j ω => indHit pt G f j ω - indSome pt G f j ω) i) zero_le_two))

/-- **Pointwise tree bound for `J'`**:
`ordEnergy J' ≤ 2 * phaseOrdEnergyR + 2 * ∑ i, ordEnergy (I_i - R_i)`. -/
theorem ordEnergy_J'_le_aux {hp : IsBias p} (S : Finset E) (v : E → Bool) (phase : ℕ)
    (largeSum : ℝ) :
    let t := exploreTreeAux pt G f p τ S v phase largeSum
    ExpTree.ordEnergy p (fun S' v' => condOn p S' (indJ' pt G f) v') S v t ≤
      2 * phaseOrdEnergyR pt G f p τ S v phase largeSum +
      2 * ∑ i : Fin m, ExpTree.ordEnergy p
        (fun S' v' => condOn p S' (fun ω => indHit pt G f i ω - indSome pt G f i ω) v')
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
        have hhi := ordEnergy_J'_le_aux (hp := hp) (insert e S)
          (Function.update v e true) phase (largeSum + p e)
        have hlo := ordEnergy_J'_le_aux (hp := hp) (insert e S)
          (Function.update v e false) phase (largeSum + p e)
        simp only [ExpTree.ordEnergy, mul_add, sum_add_distrib, ← mul_sum]
        have m1 := mul_le_mul_of_nonneg_left hhi (hp e).1
        have m0 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
        simp only [mul_add] at m1 m0
        exact (add_le_add m1 m0).trans_eq (by ring)
      · simp only [ite_eq_right hlarge]
        have hstep_comb := hitUnion_step_le pt G f p (hp := hp) hne.choose_spec
        unfold queryEnergy at hstep_comb
        have hhi := ordEnergy_J'_le_aux (hp := hp) (insert e S)
          (Function.update v e true) phase largeSum
        have hlo := ordEnergy_J'_le_aux (hp := hp) (insert e S)
          (Function.update v e false) phase largeSum
        simp only [ExpTree.ordEnergy, mul_add, sum_add_distrib, ← mul_sum]
        have mhi := mul_le_mul_of_nonneg_left hhi (hp e).1
        have mlo := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
        calc _ ≤ _ + _ + _ := add_le_add (add_le_add hstep_comb mhi) mlo
          _ = _ := by simp only [← mul_sum]; ring
    · rw [dite_eq_right hne, dite_eq_right hne]
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      exact ordEnergy_J'_le_aux (hp := hp) S v (phase + 1) largeSum
termination_by (Fintype.card E - S.card, m - phase)

/-- Product of off-guard probabilities `Q(S, v) = ∏ i, (1 - m_i(S, v))`. -/
noncomputable def prodOffMean (S : Finset E) (v : E → Bool) : ℝ :=
  ∏ i : Fin m, (1 - guardMean pt G f p S v i)

/-- Supermartingale `V(S, v) = 1 - Q(S, v) - E[J | S, v]`. -/
noncomputable def supMartV (S : Finset E) (v : E → Bool) : ℝ :=
  1 - prodOffMean pt G f p S v - condOn p S (indJ pt G f) v

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- `1 - indJ ω = ∏ i, (1 - indGuard i ω)`. -/
theorem one_sub_indJ_eq_prod (ω : E → Bool) :
    1 - indJ pt G f ω = ∏ i : Fin m, (1 - indGuard pt G f i ω) := by
  classical
  unfold indJ indGuard indTripleGuard
  by_cases h : ∃ i : Fin m, G.conn ω (f (pt.B i)) (f (pt.A i))
  · obtain ⟨i₀, hi₀⟩ := h
    rw [ite_eq_left ⟨i₀, hi₀⟩, sub_self]
    exact (prod_eq_zero (mem_univ i₀) (by rw [ite_eq_left hi₀, sub_self])).symm
  · rw [ite_eq_right h, sub_zero]
    push Not at h
    exact (prod_eq_one fun i _ => by rw [ite_eq_right (h i), sub_zero]).symm

omit [Fintype V] [DecidableEq V] in
/-- `supMartV` is a `[0, 1]`-valued supermartingale on any valid tree. -/
theorem isSupermartingale_supMartV {hp : IsBias p} {S : Finset E} {v : E → Bool}
    {t : ExpTree E (Fin m)} (ht : t.Valid S) :
    ExpTree.IsSupermartingale p (supMartV pt G f p) S v t := by
  have hmem : ∀ S' v', supMartV pt G f p S' v' ∈ Set.Icc (0 : ℝ) 1 := fun S' v' => by
    have hV : supMartV pt G f p S' v' =
        bernExp (condBias p S' v') (fun ω => ∏ i, (1 - indGuard pt G f i ω)) -
          ∏ i, (1 - bernExp (condBias p S' v') (indGuard pt G f i)) := by
      unfold supMartV prodOffMean guardMean
      rw [condOn_eq_bernExp_condBias]
      have h1 : 1 - bernExp (condBias p S' v') (indJ pt G f) =
          bernExp (condBias p S' v') (fun ω => ∏ i, (1 - indGuard pt G f i ω)) := by
        conv_lhs => rw [← bernExp_const (condBias p S' v') 1, ← bernExp_sub]
        exact bernExp_congr _ fun ω => one_sub_indJ_eq_prod pt G f ω
      have h2 : ∏ i, (1 - condOn p S' (indGuard pt G f i) v') =
          ∏ i, (1 - bernExp (condBias p S' v') (indGuard pt G f i)) :=
        prod_congr rfl fun i _ => by rw [condOn_eq_bernExp_condBias]
      rw [h2]; linarith
    have h0 := (zero_le_prod_one_sub_sub_le_sum_cov (isBias_condBias hp S' v')
      (fun i => indGuard pt G f i) (monotone_indGuard pt G f) (indGuard_mem_Icc pt G f)).1
    have hle1 : bernExp (condBias p S' v') (fun ω => ∏ i, (1 - indGuard pt G f i ω)) ≤ 1 := by
      refine (bernExp_mono (isBias_condBias hp S' v') fun ω => ?_).trans_eq (bernExp_const _ 1)
      exact prod_le_one₀ (fun i _ => sub_nonneg.2 (indGuard_mem_Icc pt G f i ω).2)
        (fun i _ => by linarith [(indGuard_mem_Icc pt G f i ω).1])
    have hprod_nn : 0 ≤ ∏ i, (1 - bernExp (condBias p S' v') (indGuard pt G f i)) :=
      prod_nonneg fun i _ => sub_nonneg.2 <|
        (bernExp_mono (isBias_condBias hp S' v') fun ω => (indGuard_mem_Icc pt G f i ω).2).trans_eq
          (bernExp_const _ 1)
    rw [hV]; exact ⟨h0, by linarith⟩
  have hstep : ∀ S' v' e, e ∉ S' →
      p e * supMartV pt G f p (insert e S') (Function.update v' e true) +
        (1 - p e) * supMartV pt G f p (insert e S') (Function.update v' e false) ≤
      supMartV pt G f p S' v' := fun S' v' e he => by
    have hJ := ExpTree.condOn_split_update p he (indJ pt G f) v'
    have hQ : prodOffMean pt G f p S' v' ≤
        p e * prodOffMean pt G f p (insert e S') (Function.update v' e true) +
          (1 - p e) * prodOffMean pt G f p (insert e S') (Function.update v' e false) := by
      have hm_eq : ∀ i : Fin m, guardMean pt G f p S' v' i =
          p e * guardMean pt G f p (insert e S') (Function.update v' e true) i +
          (1 - p e) * guardMean pt G f p (insert e S') (Function.update v' e false) i := fun i =>
        ExpTree.condOn_split_update p he (indGuard pt G f i) v'
      have hle : Function.update v' e false ≤ Function.update v' e true := fun x => by
        by_cases hx : x = e
        · subst hx; simp
        · simp [Function.update_of_ne hx]
      unfold prodOffMean
      simp_rw [hm_eq]
      exact prod_one_sub_submartingale univ (hp e).1 (hp e).2
        (fun i _ => by
          rw [guardMean, condOn_eq_bernExp_condBias]
          exact bernExp_nonneg (isBias_condBias hp _ _) fun ω => (indGuard_mem_Icc pt G f i ω).1)
        (fun i _ => by
          rw [guardMean, condOn_eq_bernExp_condBias]
          exact (bernExp_mono (isBias_condBias hp _ _) fun ω =>
            (indGuard_mem_Icc pt G f i ω).2).trans_eq (bernExp_const _ 1))
        (fun i _ => monotone_condOn hp (insert e S') (monotone_indGuard pt G f i) hle)
    unfold supMartV; linarith
  induction t generalizing S v with
  | leaf => exact hmem S v
  | ord e lo hi ihlo ihhi =>
    exact ⟨hmem S v, hstep S v e ht.1, ihhi ht.2.2, ihlo ht.2.1⟩
  | large e _ lo hi ihlo ihhi =>
    exact ⟨hmem S v, hstep S v e ht.1, ihhi ht.2.2, ihlo ht.2.1⟩

omit [Fintype V] [DecidableEq V] in
private theorem guard_step_le {hp : IsBias p} {S : Finset E} {v : E → Bool} {e : E}
    (he_not : e ∉ S) (i : Fin m) (hsum_par : ∑ j : Fin m, guardMean pt G f p S v j ≤ 1 / 4) :
    (guardMean pt G f p (insert e S) (Function.update v e true) i -
      guardMean pt G f p (insert e S) (Function.update v e false) i) ^ 2 ≤
    (16 / 9) * (prodOffMean pt G f p (insert e S) (Function.update v e true) -
      prodOffMean pt G f p (insert e S) (Function.update v e false)) ^ 2 := by
  have hle_upd : Function.update v e false ≤ Function.update v e true := fun x => by
    by_cases hx : x = e
    · subst hx; simp
    · simp [Function.update_of_ne hx]
  have hm_le : ∀ j, guardMean pt G f p (insert e S) (Function.update v e false) j ≤
      guardMean pt G f p (insert e S) (Function.update v e true) j := fun j =>
    monotone_condOn hp (insert e S) (monotone_indGuard pt G f j) hle_upd
  have hm0_le_par : ∀ j, guardMean pt G f p (insert e S) (Function.update v e false) j ≤
      guardMean pt G f p S v j := fun j => by
    have hsp := ExpTree.condOn_split_update p he_not (indGuard pt G f j) v
    have h1 := mul_le_mul_of_nonneg_left (hm_le j) (hp e).1
    change guardMean pt G f p S v j =
      p e * guardMean pt G f p (insert e S) (Function.update v e true) j +
        (1 - p e) * guardMean pt G f p (insert e S) (Function.update v e false) j at hsp
    linarith
  have hsum0 : ∑ j : Fin m, guardMean pt G f p (insert e S)
    (Function.update v e false) j ≤ 1 / 4 :=
    (sum_le_sum fun j _ => hm0_le_par j).trans hsum_par
  have hjump := prod_one_sub_jump_ge
    (fun j => by
      rw [guardMean, condOn_eq_bernExp_condBias]
      exact bernExp_nonneg (isBias_condBias hp _ _) fun ω => (indGuard_mem_Icc pt G f j ω).1)
    (fun j => by
      rw [guardMean, condOn_eq_bernExp_condBias]
      exact (bernExp_mono (isBias_condBias hp _ _) fun ω =>
        (indGuard_mem_Icc pt G f j ω).2).trans_eq (bernExp_const _ 1))
    hm_le hsum0 i
  unfold prodOffMean
  rw [sub_sq_comm (∏ j, (1 - guardMean pt G f p (insert e S) (Function.update v e true) j))]
  have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (sub_nonneg.mpr (hm_le i))) hjump 2
  linear_combination (16 / 9) * hsq

/-- Pointwise ordinary-energy bound `ordEnergy (guardMean i) ≤ (16 / 9) * ordEnergy prodOffMean`
on `exploreTreeAux`. -/
theorem ordEnergy_guardMean_le_prodOffMean {hp : IsBias p}
    (S : Finset E) (v : E → Bool) (phase : ℕ) (largeSum : ℝ) (i : Fin m) :
    let t := exploreTreeAux pt G f p τ S v phase largeSum
    ExpTree.ordEnergy p (fun S' v' => guardMean pt G f p S' v' i) S v t ≤
      (16 / 9) * ExpTree.ordEnergy p (prodOffMean pt G f p) S v t := by
  classical
  dsimp only
  unfold exploreTreeAux
  by_cases hstop : Aborted pt G f p τ S v largeSum ∨ m ≤ phase
  · rw [dite_eq_left hstop]; simp [ExpTree.ordEnergy]
  · rw [dite_eq_right hstop]; dsimp only
    set i0 : Fin m := ⟨phase, Nat.lt_of_not_ge (fun h => hstop (.inr h))⟩
    by_cases hne : (candEdges pt G f S v i0).Nonempty
    · rw [dite_eq_left hne]
      set e := hne.choose
      have he_not : e ∉ S := notMem_of_mem_candEdges pt G f hne.choose_spec
      have _hdec := card_sub_insert_lt he_not
      by_cases hlarge : 1 - 2 * τ ≤ guardMean pt G f p (insert e S) (Function.update v e true) i0
      · rw [ite_eq_left hlarge]
        have hhi := ordEnergy_guardMean_le_prodOffMean (hp := hp)
          (insert e S) (Function.update v e true) phase (largeSum + p e) i
        have hlo := ordEnergy_guardMean_le_prodOffMean (hp := hp)
          (insert e S) (Function.update v e false) phase (largeSum + p e) i
        simp only [ExpTree.ordEnergy]
        have m1 := mul_le_mul_of_nonneg_left hhi (hp e).1
        have m0 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
        exact (add_le_add m1 m0).trans_eq (by ring)
      · rw [ite_eq_right hlarge]
        have hnab : ¬Aborted pt G f p τ S v largeSum := fun h => hstop (.inl h)
        have hsum_par : ∑ j : Fin m, guardMean pt G f p S v j ≤ 1 / 4 :=
          not_lt.1 fun h => hnab (.inl h)
        have hsq := guard_step_le pt G f p (hp := hp) he_not i hsum_par
        have hhi := ordEnergy_guardMean_le_prodOffMean (hp := hp)
          (insert e S) (Function.update v e true) phase largeSum i
        have hlo := ordEnergy_guardMean_le_prodOffMean (hp := hp)
          (insert e S) (Function.update v e false) phase largeSum i
        simp only [ExpTree.ordEnergy]
        have h0 := mul_le_mul_of_nonneg_left hsq (mul_nonneg (hp e).1 (sub_nonneg.2 (hp e).2))
        have m1 := mul_le_mul_of_nonneg_left hhi (hp e).1
        have m0 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.2 (hp e).2)
        exact (add_le_add (add_le_add h0 m1) m0).trans_eq (by ring)
    · rw [dite_eq_right hne]
      have _hph : m - (phase + 1) < m - phase :=
        Nat.sub_succ_lt_self m phase (Nat.lt_of_not_ge (fun h => hstop (.inr h)))
      exact ordEnergy_guardMean_le_prodOffMean (hp := hp) S v (phase + 1) largeSum i
termination_by (Fintype.card E - S.card, m - phase)

private theorem phase_energy_le {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    (hsum_split : ∑ j : Fin m, bernExp p (indSplit pt G f j) ≤ τ ^ 4) :
    phaseOrdEnergyR pt G f p τ (detSet p) (detVal p) 0 0 ≤ 12 * τ ^ 2 := by
  set t := exploreTree pt G f p τ
  have ht_val : t.Valid (detSet p) := exploreTree_valid pt G f p τ
  have h1 := phaseOrdEnergyR_le_sum_ordEnergy pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ)
    (detSet p) (detVal p) 0 0
  have hpure : ∑ j : Fin m,
      (ExpTree.ordEnergy p (fun S' v' => condOn p S' (indPure2 pt G f j) v')
          (detSet p) (detVal p) t +
       ExpTree.ordEnergy p (fun S' v' => condOn p S' (indPure3 pt G f j) v')
          (detSet p) (detVal p) t) ≤ τ ^ 4 := by
    calc _ ≤ ∑ j : Fin m, (bernCov p (indPure2 pt G f j) (indPure2 pt G f j) +
            bernCov p (indPure3 pt G f j) (indPure3 pt G f j)) :=
          sum_le_sum fun j _ => add_le_add
            ((ExpTree.ordEnergy_le_normEnergy hp _ _ _ _).trans
              (normEnergy_condOn_le_bernVar_det hp _ ht_val))
            ((ExpTree.ordEnergy_le_normEnergy hp _ _ _ _).trans
              (normEnergy_condOn_le_bernVar_det hp _ ht_val))
      _ ≤ ∑ j : Fin m, (bernExp p (indPure2 pt G f j) + bernExp p (indPure3 pt G f j)) :=
          sum_le_sum fun j _ => add_le_add
            (bernCov_self_le_bernExp hp fun _ => by
              unfold indPure2 indTriplePure2; split_ifs <;> norm_num)
            (bernCov_self_le_bernExp hp fun _ => by
              unfold indPure3 indTriplePure3; split_ifs <;> norm_num)
      _ ≤ ∑ j : Fin m, bernExp p (indSplit pt G f j) := sum_le_sum fun j _ => by
          rw [← bernExp_add]; refine bernExp_mono hp fun ω => ?_
          unfold indPure2 indPure3 indSplit indTriplePure2 indTriplePure3 indTripleSplit
          by_cases h12 : G.conn ω (f (pt.B j)) (f (pt.A j)) <;>
            by_cases h13 : G.conn ω (f (pt.B j)) (f (pt.C j)) <;>
            by_cases h23 : G.conn ω (f (pt.A j)) (f (pt.C j)) <;> simp [h12, h13, h23]
      _ ≤ τ ^ 4 := hsum_split
  have hRG : ∑ j : Fin m, ExpTree.ordEnergy p
      (fun S' v' => condOn p S' (fun ω => indSome pt G f j ω - indGuard pt G f j ω) v')
      (detSet p) (detVal p) t ≤ τ ^ 4 := by
    calc _ ≤ ∑ j : Fin m, bernCov p (fun ω => indSome pt G f j ω - indGuard pt G f j ω)
            (fun ω => indSome pt G f j ω - indGuard pt G f j ω) :=
          sum_le_sum fun j _ => (ExpTree.ordEnergy_le_normEnergy hp _ _ _ _).trans
            (normEnergy_condOn_le_bernVar_det hp _ ht_val)
      _ ≤ ∑ j : Fin m, bernExp p (fun ω => indSome pt G f j ω - indGuard pt G f j ω) :=
          sum_le_sum fun j _ => bernCov_self_le_bernExp hp fun ω => by
            unfold indSome indGuard indTripleSome indTripleGuard
            by_cases h12 : G.conn ω (f (pt.B j)) (f (pt.A j)) <;>
              by_cases h13 : G.conn ω (f (pt.B j)) (f (pt.C j)) <;>
              by_cases h23 : G.conn ω (f (pt.A j)) (f (pt.C j)) <;> simp [h12, h13, h23]
      _ ≤ ∑ j : Fin m, bernExp p (indSplit pt G f j) := sum_le_sum fun j _ =>
          bernExp_mono hp fun ω => by
            unfold indSome indGuard indSplit indTripleSome indTripleGuard indTripleSplit
            by_cases h12 : G.conn ω (f (pt.B j)) (f (pt.A j)) <;>
              by_cases h13 : G.conn ω (f (pt.B j)) (f (pt.C j)) <;>
              by_cases h23 : G.conn ω (f (pt.A j)) (f (pt.C j)) <;> simp [h12, h13, h23]
      _ ≤ τ ^ 4 := hsum_split
  have h1' : (8 / τ ^ 2) * τ ^ 4 + (4 / τ ^ 2) * τ ^ 4 = 12 * τ ^ 2 := by
    have hne : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ0.ne'
    field_simp [hne]; ring
  have hm1 := mul_le_mul_of_nonneg_left hpure (show 0 ≤ 8 / τ ^ 2 by positivity)
  have hm2 := mul_le_mul_of_nonneg_left hRG (show 0 ≤ 4 / τ ^ 2 by positivity)
  change phaseOrdEnergyR pt G f p τ (detSet p) (detVal p) 0 0 ≤
    8 / τ ^ 2 * ∑ j : Fin m,
      (ExpTree.ordEnergy p (fun S' v' => condOn p S' (indPure2 pt G f j) v') (detSet p)
          (detVal p) t +
       ExpTree.ordEnergy p (fun S' v' => condOn p S' (indPure3 pt G f j) v') (detSet p)
          (detVal p) t) +
    4 / τ ^ 2 * ∑ j : Fin m,
      ExpTree.ordEnergy p
        (fun S' v' => condOn p S' (fun ω => indSome pt G f j ω - indGuard pt G f j ω) v')
        (detSet p) (detVal p) t at h1
  linarith

private theorem ordEnergy_neg {E Tag : Type*} [DecidableEq E] (p : E → ℝ)
    (a : Finset E → (E → Bool) → ℝ) (S : Finset E) (v : E → Bool) (t : ExpTree E Tag) :
    ExpTree.ordEnergy p (fun S v => -a S v) S v t = ExpTree.ordEnergy p a S v t := by
  induction t generalizing S v with
  | leaf => rfl
  | ord e lo hi ihlo ihhi =>
    simp only [ExpTree.ordEnergy, ihlo, ihhi, neg_sub_neg,
      sub_sq_comm (a _ (Function.update v e false))]
  | large e _ lo hi ihlo ihhi => simp only [ExpTree.ordEnergy, ihlo, ihhi]

/-- **Guard energy bound**: under `ContactHyp`, `ordEnergy (guardMean i) ≤ 200 * τ ^ 2`
for every port `i : Fin m`. -/
theorem ordEnergy_guardMean_le [Finite T] {hp : IsBias p} {hτ0 : 0 < τ} {hτ : τ ≤ 1 / 32}
    (hhyp : pt.ContactHyp (G.termLaw f p) τ) (i : Fin m) :
    ExpTree.ordEnergy p (fun S' v' => guardMean pt G f p S' v' i)
      (detSet p) (detVal p) (exploreTree pt G f p τ) ≤ 200 * τ ^ 2 := by
  classical
  set t := exploreTree pt G f p τ
  have ht_val : t.Valid (detSet p) := exploreTree_valid pt G f p τ
  -- Relate `ContactHyp` sums to `bernExp` of `indSplit`, `indLeak`, and `bernCov` of `indGuard`
  have hsplit_eq : ∀ j : Fin m, lawProb (G.termLaw f p) (pt.splitEvent j) =
      bernExp p (indSplit pt G f j) := fun j => by
    rw [lawProb_termLaw, bernProb_def]
    refine bernExp_congr p fun ω => ?_
    simp [PortTriple.splitEvent, indSplit, indTripleSplit, Set.indicator_apply]
  have hleak_ge : ∀ j : Fin m,
      bernExp p (fun ω => if ¬G.conn ω (f (pt.B j)) (f (pt.A j)) ∧
          ∃ k : Fin m, k ≠ j ∧ G.conn ω (f (pt.B j)) (f (pt.B k)) then (1 : ℝ) else 0) ≤
        lawProb (G.termLaw f p) (pt.leakEvent j) := fun j => by
    rw [lawProb_termLaw, bernProb_def]
    refine bernExp_mono hp fun ω => ?_
    by_cases h : ¬G.conn ω (f (pt.B j)) (f (pt.A j)) ∧
        ∃ k : Fin m, k ≠ j ∧ G.conn ω (f (pt.B j)) (f (pt.B k))
    · rw [ite_eq_left h, Set.indicator_of_mem]
      · exact le_rfl
      · exact ⟨h.1, .inl h.2⟩
    · rw [ite_eq_right h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hcov_eq : ∀ j k : Fin m, pt.guardCov (G.termLaw f p) j k =
      bernCov p (indGuard pt G f j) (indGuard pt G f k) := fun j k => by
    rw [PortTriple.guardCov_termLaw]; rfl
  have hcov_nn : ∀ j k : Fin m, 0 ≤ bernCov p (indGuard pt G f j) (indGuard pt G f k) := fun j k =>
    bernCov_nonneg hp (monotone_indGuard pt G f j) (monotone_indGuard pt G f k)
  have hsplit_nn : ∀ j : Fin m, 0 ≤ lawProb (G.termLaw f p) (pt.splitEvent j) := fun j =>
    lawProb_nonneg (G.termLaw_nonneg f hp) _
  have hleak_nn : ∀ j : Fin m, 0 ≤ lawProb (G.termLaw f p) (pt.leakEvent j) := fun j =>
    lawProb_nonneg (G.termLaw_nonneg f hp) _
  have hsum_split : ∑ j : Fin m, bernExp p (indSplit pt G f j) ≤ τ ^ 4 := by
    have h1 : ∑ j : Fin m, bernExp p (indSplit pt G f j) ≤
        ∑ j : Fin m, (lawProb (G.termLaw f p) (pt.splitEvent j) +
          lawProb (G.termLaw f p) (pt.leakEvent j)) :=
      sum_le_sum fun j _ => by rw [hsplit_eq j]; linarith [hleak_nn j]
    have h2 : 0 ≤ ∑ j : Fin m, ∑ k : Fin m with j < k, pt.guardCov (G.termLaw f p) j k :=
      sum_nonneg fun j _ => sum_nonneg fun k _ => by rw [hcov_eq]; exact hcov_nn j k
    unfold PortTriple.ContactHyp at hhyp; linarith
  have hsum_sl : ∑ j : Fin m, (lawProb (G.termLaw f p) (pt.splitEvent j) +
      lawProb (G.termLaw f p) (pt.leakEvent j)) ≤ τ ^ 4 := by
    have h2 : 0 ≤ ∑ j : Fin m, ∑ k : Fin m with j < k, pt.guardCov (G.termLaw f p) j k :=
      sum_nonneg fun j _ => sum_nonneg fun k _ => by rw [hcov_eq]; exact hcov_nn j k
    unfold PortTriple.ContactHyp at hhyp; linarith
  have hsum_cov : ∑ j : Fin m, ∑ k : Fin m with j < k,
      bernCov p (indGuard pt G f j) (indGuard pt G f k) ≤ τ ^ 4 := by
    have h1 : 0 ≤ ∑ j : Fin m, (lawProb (G.termLaw f p) (pt.splitEvent j) +
        lawProb (G.termLaw f p) (pt.leakEvent j)) :=
      sum_nonneg fun j _ => add_nonneg (hsplit_nn j) (hleak_nn j)
    unfold PortTriple.ContactHyp at hhyp
    simp_rw [hcov_eq] at hhyp; linarith
  have hR_le := phase_energy_le pt G f p τ (hp := hp) (hτ0 := hτ0) (hτ := hτ) hsum_split
  have hJ'_le : ExpTree.ordEnergy p (fun S' v' => condOn p S' (indJ' pt G f) v')
      (detSet p) (detVal p) t ≤ 24 * τ ^ 2 + 2 * τ ^ 4 := by
    have h1 := ordEnergy_J'_le_aux pt G f p τ (hp := hp) (detSet p) (detVal p) 0 0
    have hIR : ∑ j : Fin m, ExpTree.ordEnergy p
        (fun S' v' => condOn p S' (fun ω => indHit pt G f j ω - indSome pt G f j ω) v')
        (detSet p) (detVal p) t ≤ τ ^ 4 := by
      calc _ ≤ ∑ j : Fin m, bernCov p (fun ω => indHit pt G f j ω - indSome pt G f j ω)
              (fun ω => indHit pt G f j ω - indSome pt G f j ω) :=
            sum_le_sum fun j _ => (ExpTree.ordEnergy_le_normEnergy hp _ _ _ _).trans
              (normEnergy_condOn_le_bernVar_det hp _ ht_val)
        _ ≤ ∑ j : Fin m, bernExp p (fun ω => (indHit pt G f j ω - indSome pt G f j ω) ^ 2) :=
            sum_le_sum fun j _ => by
              rw [bernCov]
              have hsq : bernExp p (fun ω => (indHit pt G f j ω - indSome pt G f j ω) *
                  (indHit pt G f j ω - indSome pt G f j ω)) =
                  bernExp p (fun ω => (indHit pt G f j ω - indSome pt G f j ω) ^ 2) :=
                bernExp_congr p fun ω => (sq _).symm
              rw [hsq]
              exact sub_le_self _ (mul_self_nonneg _)
        _ ≤ ∑ j : Fin m, (lawProb (G.termLaw f p) (pt.splitEvent j) +
              lawProb (G.termLaw f p) (pt.leakEvent j)) := sum_le_sum fun j _ => by
            have hpt : bernExp p (fun ω => (indHit pt G f j ω - indSome pt G f j ω) ^ 2) ≤
                bernExp p (indSplit pt G f j) +
                bernExp p (fun ω => if ¬G.conn ω (f (pt.B j)) (f (pt.A j)) ∧
                  ∃ k : Fin m, k ≠ j ∧ G.conn ω (f (pt.B j)) (f (pt.B k)) then (1 : ℝ) else 0) := by
              rw [← bernExp_add]; refine bernExp_mono hp fun ω => ?_
              unfold indHit indSome indSplit indTripleSome indTripleSplit
              by_cases h12 : G.conn ω (f (pt.B j)) (f (pt.A j))
              · simp [h12]; split_ifs <;> norm_num
              · by_cases hBB : ∃ k : Fin m, k ≠ j ∧ G.conn ω (f (pt.B j)) (f (pt.B k))
                · by_cases h13 : G.conn ω (f (pt.B j)) (f (pt.C j)) <;>
                    by_cases h23 : G.conn ω (f (pt.A j)) (f (pt.C j)) <;> simp [h12, hBB, h13, h23]
                · by_cases h13 : G.conn ω (f (pt.B j)) (f (pt.C j)) <;>
                    by_cases h23 : G.conn ω (f (pt.A j)) (f (pt.C j)) <;> simp [h12, hBB, h13, h23]
            rw [hsplit_eq j]; linarith [hleak_ge j]
        _ ≤ τ ^ 4 := hsum_sl
    change ExpTree.ordEnergy p (fun S' v' => condOn p S' (indJ' pt G f) v')
      (detSet p) (detVal p) t ≤
      2 * phaseOrdEnergyR pt G f p τ (detSet p) (detVal p) 0 0 +
      2 * ∑ j : Fin m, ExpTree.ordEnergy p
        (fun S' v' => condOn p S' (fun ω => indHit pt G f j ω - indSome pt G f j ω) v')
        (detSet p) (detVal p) t at h1
    linarith
  have hJJ'_le : ExpTree.ordEnergy p
      (fun S' v' => condOn p S' (fun ω => indJ' pt G f ω - indJ pt G f ω) v')
      (detSet p) (detVal p) t ≤ τ ^ 4 := by
    calc _ ≤ bernCov p (fun ω => indJ' pt G f ω - indJ pt G f ω)
            (fun ω => indJ' pt G f ω - indJ pt G f ω) :=
          (ExpTree.ordEnergy_le_normEnergy hp _ _ _ _).trans
            (normEnergy_condOn_le_bernVar_det hp _ ht_val)
      _ ≤ bernExp p (fun ω => indJ' pt G f ω - indJ pt G f ω) :=
          bernCov_self_le_bernExp hp fun ω => by
            unfold indJ' indJ
            by_cases h : ∃ j, G.conn ω (f (pt.B j)) (f (pt.A j))
            · obtain ⟨j, hj⟩ := h
              rw [ite_eq_left ⟨j, .inl hj⟩, ite_eq_left ⟨j, hj⟩]; norm_num
            · rw [ite_eq_right h]; split_ifs <;> norm_num
      _ ≤ ∑ j : Fin m, lawProb (G.termLaw f p) (pt.leakEvent j) := by
          have h1 : bernExp p (fun ω => indJ' pt G f ω - indJ pt G f ω) ≤
              ∑ j : Fin m, bernExp p (fun ω => if ¬G.conn ω (f (pt.B j)) (f (pt.A j)) ∧
                ∃ k : Fin m, k ≠ j ∧ G.conn ω (f (pt.B j)) (f (pt.B k)) then (1 : ℝ) else 0) := by
            rw [← bernExp_finset_sum]; refine bernExp_mono hp fun ω => ?_
            unfold indJ' indJ
            by_cases hJ : ∃ j, G.conn ω (f (pt.B j)) (f (pt.A j))
            · obtain ⟨j₀, hj₀⟩ := hJ
              rw [ite_eq_left ⟨j₀, .inl hj₀⟩, ite_eq_left ⟨j₀, hj₀⟩, sub_self]
              exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
            · rw [ite_eq_right hJ, sub_zero]
              by_cases hJ' : ∃ j, G.conn ω (f (pt.B j)) (f (pt.A j)) ∨
                  ∃ k, k ≠ j ∧ G.conn ω (f (pt.B j)) (f (pt.B k))
              · obtain ⟨j₀, hj₀ | hBB⟩ := hJ'
                · exact absurd ⟨j₀, hj₀⟩ hJ
                · rw [ite_eq_left ⟨j₀, .inr hBB⟩]
                  have hn : ¬G.conn ω (f (pt.B j₀)) (f (pt.A j₀)) := fun h => hJ ⟨j₀, h⟩
                  calc (1 : ℝ) = (if ¬G.conn ω (f (pt.B j₀)) (f (pt.A j₀)) ∧
                          ∃ k, k ≠ j₀ ∧ G.conn ω (f (pt.B j₀)) (f (pt.B k)) then 1 else 0) := by
                        rw [ite_eq_left ⟨hn, hBB⟩]
                    _ ≤ ∑ j : Fin m, (if ¬G.conn ω (f (pt.B j)) (f (pt.A j)) ∧
                          ∃ k, k ≠ j ∧ G.conn ω (f (pt.B j)) (f (pt.B k)) then (1 : ℝ) else 0) :=
                        single_le_sum (f := fun j : Fin m =>
                          if ¬G.conn ω (f (pt.B j)) (f (pt.A j)) ∧
                            ∃ k, k ≠ j ∧ G.conn ω (f (pt.B j)) (f (pt.B k)) then (1 : ℝ) else 0)
                          (fun _ _ => by split_ifs <;> norm_num) (mem_univ j₀)
              · rw [ite_eq_right hJ']
                exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
          exact h1.trans (sum_le_sum fun j _ => hleak_ge j)
      _ ≤ τ ^ 4 := (sum_le_sum fun j _ => by linarith [hsplit_nn j]).trans hsum_sl
  have hV_le : ExpTree.ordEnergy p (supMartV pt G f p) (detSet p) (detVal p) t ≤ 3 * τ ^ 4 := by
    have h1 := (ExpTree.ordEnergy_le_normEnergy hp (supMartV pt G f p)
      (detSet p) (detVal p) t).trans
      (ExpTree.normEnergy_le_three_mul_of_supermartingale hp
        (isSupermartingale_supMartV pt G f p (hp := hp) (v := detVal p) ht_val))
    have hV0 : supMartV pt G f p (detSet p) (detVal p) ≤ τ ^ 4 := by
      have hEq : supMartV pt G f p (detSet p) (detVal p) =
          bernExp p (fun ω => ∏ j, (1 - indGuard pt G f j ω)) -
            ∏ j, (1 - bernExp p (indGuard pt G f j)) := by
        unfold supMartV prodOffMean guardMean
        rw [condOn_detSet]
        have h1' : 1 - bernExp p (indJ pt G f) =
            bernExp p (fun ω => ∏ j, (1 - indGuard pt G f j ω)) := by
          conv_lhs => rw [← bernExp_const p 1, ← bernExp_sub]
          exact bernExp_congr p fun ω => one_sub_indJ_eq_prod pt G f ω
        have h2' : ∏ j, (1 - condOn p (detSet p) (indGuard pt G f j) (detVal p)) =
            ∏ j, (1 - bernExp p (indGuard pt G f j)) :=
          prod_congr rfl fun j _ => by rw [condOn_detSet]
        rw [h2']; linarith
      rw [hEq]
      exact (zero_le_prod_one_sub_sub_le_sum_cov hp (fun j => indGuard pt G f j)
        (monotone_indGuard pt G f) (indGuard_mem_Icc pt G f)).2.trans hsum_cov
    have hsq_nn : 0 ≤ supMartV pt G f p (detSet p) (detVal p) ^ 2 := sq_nonneg _
    linarith
  have hQ_le : ExpTree.ordEnergy p (prodOffMean pt G f p)
    (detSet p) (detVal p) t ≤ 111 * τ ^ 2 := by
    have hEq : (fun S' v' => 1 - prodOffMean pt G f p S' v') =
        fun S' v' => condOn p S' (indJ' pt G f) v' +
          (-(condOn p S' (fun ω => indJ' pt G f ω - indJ pt G f ω) v')) +
          supMartV pt G f p S' v' := by
      funext S' v'; unfold supMartV
      simp only [condOn_eq_bernExp_condBias, bernExp_sub]; ring
    rw [← ordEnergy_one_sub p (prodOffMean pt G f p), hEq]
    have h3 := ordEnergy_add3_le hp
      (fun S' v' => condOn p S' (indJ' pt G f) v')
      (fun S' v' => -(condOn p S' (fun ω => indJ' pt G f ω - indJ pt G f ω) v'))
      (supMartV pt G f p) (detSet p) (detVal p) t
    rw [ordEnergy_neg] at h3
    have hτ4 : τ ^ 4 ≤ τ ^ 2 := pow_le_pow_of_le_one hτ0.le (by linarith only [hτ]) (by decide)
    linarith only [h3, hJ'_le, hJJ'_le, hV_le, hτ4, sq_nonneg τ]
  have hm_le := ordEnergy_guardMean_le_prodOffMean pt G f p τ (hp := hp) (detSet p) (detVal p) 0 0 i
  change ExpTree.ordEnergy p (fun S' v' => guardMean pt G f p S' v' i) (detSet p) (detVal p) t ≤
    16 / 9 * ExpTree.ordEnergy p (prodOffMean pt G f p) (detSet p) (detVal p) t at hm_le
  linarith [sq_nonneg τ]

end Percolation.SiteTrigger
