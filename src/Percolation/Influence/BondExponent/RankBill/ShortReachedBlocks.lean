/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.RankBill.ShortPartitionCharge
public import Percolation.Influence.BondExponent.Freeze.Fresh
public import Percolation.Tools.Probability.MarkedPoisson.MarkAlgebra
public import Percolation.Tools.Probability.MarkedPoisson.SplitMarks

/-!
# Reached blocks and the short-step rank payment

A last counterexample in increasing mark order would have only harmless omissions above it.
Thus every edge with positive retention is reached already in the exposed configuration.
Apply the partition charge bound to a fresh completion and average at fixed age.
See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory

namespace Percolation.Influence.BondExponent

variable {V E : Type*} [Fintype V] (G : Network V E) (π : Setoid V) (a b : V)

/-- Both ends of every positive-length residual edge have reached the threshold in the
exposed configuration. This holds even for tied marks or marks outside the unit interval. -/
theorem wbEdge_wbExposed_of_pos (L : ℝ) (w : List (E × ℝ)) {e : E}
    (he : 0 < wbFreezeTime G π a b L w e) :
    wbEdge G π a b (wbExposed G π a b L w) (bThresh ^ 2 * Real.exp (2 * L)) e := by
  classical
  let X := wbExposed G π a b L w
  let T := wbFreezeTime G π a b L w
  let s := bThresh ^ 2 * Real.exp (2 * L)
  let good := wbEdge G π a b X s
  let bad := w.toFinset.filter fun p => 0 < p.2 ∧ p.2 < T p.1 ∧ ¬good p.1
  have transfer {v : ℝ} (hv : 0 ≤ v) (hmax : ∀ p ∈ bad, p.2 ≤ v) {i : E} (hi : v < T i) :
      good i := by
    let Y := fun j => decide (good j)
    have hY (j : E) (hj : Y j = true) : wbEdge G π a b X s j := of_decide_eq_true hj
    have hle : wbOpen w v ≤ X ⊔ Y := by
      intro j
      refine Bool.le_iff_imp.mpr fun hj => ?_
      obtain ⟨p, hp, rfl, hvp⟩ := wbOpen_eq_true.mp hj
      simp only [Pi.sup_apply, Bool.sup_eq_bor, Bool.or_eq_true]
      rcases le_or_gt (T p.1) p.2 with ht | ht
      · exact .inl ((wbExposed_eq_true G π a b).mpr ⟨p, hp, rfl, ht⟩)
      refine .inr (decide_eq_true (Classical.byContradiction fun hn => hvp.not_ge (hmax p ?_)))
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr hp, hv.trans_lt hvp, ht, hn⟩
    have h := ((lt_wbFreezeTime_iff G π a b L w i hv).mp hi).2
    exact fun x hx => (wbReached_sup_of_wbEdge G π a b hY x).mp
      (wbReached_mono G π a b hle le_rfl (h x hx))
  by_cases h : bad.Nonempty
  · obtain ⟨p, hp, hmax⟩ := bad.exists_max_image Prod.snd h
    obtain ⟨hp0, hpT, hn⟩ := (mem_filter.mp hp).2
    exact (hn (transfer hp0.le hmax hpT)).elim
  · exact transfer le_rfl (fun p hp => (h ⟨p, hp⟩).elim) he

namespace Short

variable {m l : ℕ}

private theorem measurable_cut (ρ : Fin m → E) (t : ℝ) :
    Measurable fun u : Fin m → ℝ => wbOpen (List.ofFn fun k => (ρ k, u k)) t := by
  refine measurable_pi_iff.mpr fun e => measurable_to_bool ?_
  simp only [Set.preimage, Set.mem_singleton_iff, wbOpen_ofFn, measurableSet_setOfPred]
  exact Measurable.exists fun k => measurable_const.and
    (measurable_lt.comp (measurable_const.prodMk (measurable_pi_apply k)))

private theorem cut_append [DecidableEq E] (ρ : Fin m → E) (σ : Fin l → E)
    {u : Fin m → ℝ} {v : Fin l → ℝ} {t : ℝ} (hu : ∀ k, t < u k) (hv : ∀ j, v j ≤ t) :
    wbOpen (List.ofFn fun k => (Fin.append ρ σ k, Fin.append u v k)) t = occupied ρ := by
  funext e
  rw [Bool.eq_iff_iff, wbOpen_ofFn, occupied_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩
    revert hk
    refine Fin.addCases (fun i hi => ⟨i, ?_⟩) (fun j hj => ?_) k
    · exact (Fin.append_left ρ σ i).symm.trans hi.1
    · exact ((hv j).not_gt ((Fin.append_right u v j) ▸ hj.2)).elim
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.castAdd l i, Fin.append_left _ _ _, by rw [Fin.append_left]; exact hu i⟩

variable [Fintype E] [DecidableEq E] {r : E → ℝ} {L : ℝ}

omit [DecidableEq E] in
private theorem marks_congr (r : E → ℝ)
    {f g : ∀ m : ℕ, (Fin m → E) → (Fin m → ℝ) → ℝ}
    (h : ∀ m ρ u, (∀ i, u i ∈ Set.Ioo (0 : ℝ) 1) → f m ρ u = g m ρ u) :
    markedPoissonExp r (fun m ρ _ u => f m ρ u) = markedPoissonExp r (fun m ρ _ u => g m ρ u) := by
  rw [markedPoissonExp_def, markedPoissonExp_def]
  refine tsum_congr fun n => ?_
  unfold poissonTerm
  congr 1
  refine sum_congr rfl fun ρ _ => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae ?_)
  filter_upwards [ae_unitCubeMeas_mem_Ioo n] with u hu using h n ρ u hu

private theorem cut_mean (hr : ∀ e, 0 ≤ r e) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1)
    {f : (E → Bool) → ℝ} {M : ℝ} (hf : ∀ O, f O ∈ Set.Icc 0 M) :
    (markedPoissonExp r fun _ ρ _ u => f (wbOpen (List.ofFn fun k => (ρ k, u k)) t)) =
      bernExp (rateBias fun e => (1 - t) * r e) f := by
  have hsplit := markedPoissonExp_split_marks (t := fun _ => t) hr (fun _ => ⟨ht0, ht.le⟩)
    (fun _ ρ _ u => f (wbOpen (List.ofFn fun k => (ρ k, u k)) t)) (C := M)
    (fun _ _ _ _ => ⟨(hf _).1, (hf _).2.trans
      (le_mul_of_one_le_right ((hf ⊥).1.trans (hf ⊥).2) (by simp))⟩)
    (fun _ σ ρ _ u => by
      apply congrArg f
      funext e
      rw [Bool.eq_iff_iff, wbOpen_ofFn, wbOpen_ofFn]
      exact (σ.surjective.exists (p := fun k => ρ k = e ∧ t < u k)).symm)
    (fun _ ρ => ((measurable_of_countable f).comp
      ((measurable_cut ρ t).comp measurable_snd)).aestronglyMeasurable)
  rw [hsplit, ← markedPoissonExp_occupied]
  refine marks_congr _ (fun n ρ u hu => ?_)
  refine Eq.trans ?_ (markedPoissonExp_const (fun e => t * r e) (f (occupied ρ)))
  refine marks_congr _ (fun l σ v hv => ?_)
  exact congrArg f (cut_append ρ σ
    (u := fun i => t + (1 - t) * u i) (v := fun i => t * v i)
    (fun i => lt_add_of_pos_right _ (mul_pos (sub_pos.mpr ht) (hu i).1))
    (fun j => mul_le_of_le_one_right ht0 (hv j).2.le))

private theorem conditional_payment (hr : ∀ e, 0 ≤ r e) (w : List (E × ℝ)) (L : ℝ) :
    let X := wbExposed G π a b L w
    let C := wbOpen w (Real.exp (-L))
    let q := fun e => wbFreezeTime G π a b L w e * r e
    let s := bThresh ^ 2 * Real.exp (2 * L)
    let F := fun O => (openRank G π O : ℝ) - deduction G π a b s O
    s * expOpenRank G (π ⊔ G.conn X) q + F C ≤
      bernExp (rateBias q) (fun Y => F (X ⊔ Y) + s) := by
  intro X C q s F
  have hq (e : E) : 0 ≤ q e := mul_nonneg (wbFreezeTime_nonneg G π a b L w e) (hr e)
  have hC : C ≤ X := by
    intro e
    refine Bool.le_iff_imp.mpr fun he => ?_
    obtain ⟨p, hp, rfl, ht⟩ := wbOpen_eq_true.mp he
    exact (wbExposed_eq_true G π a b).mpr ⟨p, hp, rfl,
      (wbFreezeTime_le_exp_neg G π a b L w p.1).trans ht.le⟩
  rw [expOpenRank_def, ← bernExp_const_mul, ← bernExp_const (rateBias q) (F C), ← bernExp_add]
  refine sum_le_sum fun Y _ => ?_
  rcases (bernWeight_nonneg (isBias_rateBias hq) Y).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (rank_charge_le π a b s G (by unfold s; positivity) hC ?_) h.le
  intro e he
  refine wbEdge_wbExposed_of_pos G π a b L w (lt_of_le_of_ne
    (wbFreezeTime_nonneg G π a b L w e) ?_)
  intro heq
  have hzero : q e = 0 := by unfold q; rw [← heq, zero_mul]
  exact Bool.false_ne_true (((bernWeight_rateBias_pos_iff hq).mp h e hzero).symm.trans he)

omit [DecidableEq E] in
private theorem average_add_le (hr : ∀ e, 0 ≤ r e)
    {f g h : ∀ n : ℕ, (Fin n → E) → (Fin n → ℝ) → ℝ} {A B C : ℝ}
    (hf : ∀ n ρ u, |f n ρ u| ≤ A) (hg : ∀ n ρ u, |g n ρ u| ≤ B)
    (hh : ∀ n ρ u, |h n ρ u| ≤ C) (mf : ∀ n ρ, Measurable (f n ρ))
    (mg : ∀ n ρ, Measurable (g n ρ)) (mh : ∀ n ρ, Measurable (h n ρ))
    (hle : ∀ n ρ u, f n ρ u + g n ρ u ≤ h n ρ u) :
    markedPoissonExp r (fun n ρ _ u => f n ρ u) + markedPoissonExp r (fun n ρ _ u => g n ρ u) ≤
      markedPoissonExp r (fun n ρ _ u => h n ρ u) := by
  rw [← markedPoissonExp_swap_su r f, ← markedPoissonExp_swap_su r g,
    ← markedPoissonExp_swap_su r h, ← markedPoissonExp_add_s hr hf hg mf mg]
  exact markedPoissonExp_mono_s hr (f := fun n ρ u => f n ρ u + g n ρ u)
    (fun n ρ u => (abs_add_le ..).trans (add_le_add (hf n ρ u) (hg n ρ u))) hh
    (fun n ρ => (mf n ρ).add (mg n ρ)) mh hle

/-- At fixed age the mean residual rank is paid by the difference of two ordinary
Bernoulli expectations and a single terminal bonus. -/
theorem mean_payment (hr : ∀ e, 0 ≤ r e) (hL : 0 < L)
    (hcut : L ≤ bondLongCutoff (expOpenRank G π r)) :
    let s := bThresh ^ 2 * Real.exp (2 * L)
    let q := fun e => (1 - Real.exp (-L)) * r e
    s * markedPoissonExp r (fun _ ρ _ u => bondOutVol G π r a b L ρ u) +
      (expOpenRank G π q - bernExp (rateBias q) (deduction G π a b s)) ≤
    expOpenRank G π r - bernExp (rateBias r) (deduction G π a b s) + s := by
  intro s q
  let F (O : E → Bool) := (openRank G π O : ℝ) - deduction G π a b s O
  let H (O : E → Bool) := F O + s
  have hs : 0 ≤ s := by unfold s; positivity
  have hF (O) : F O ∈ Set.Icc 0 (Fintype.card V : ℝ) := by
    have hd := deduction_mem π a b s G hs O
    exact ⟨sub_nonneg.mpr hd.2, (sub_le_self _ hd.1).trans (Nat.cast_le.mpr
      (openRank_le_card G π O))⟩
  have hH (O) : 0 ≤ H O := add_nonneg (hF O).1 hs
  have hcutMean := cut_mean hr (Real.exp_pos (-L)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)) hF
  have hfull := markedPoissonExp_wbFreeze_fresh_const G π a b hr hL.le hH
  have hq : bernExp (rateBias q) F = expOpenRank G π q - bernExp (rateBias q)
      (deduction G π a b s) := bernExp_sub ..
  have hrH : bernExp (rateBias r) H = expOpenRank G π r - bernExp (rateBias r)
      (deduction G π a b s) + s := by
    unfold H F
    rw [bernExp_add, bernExp_const, bernExp_sub, expOpenRank_def]
  rw [← hq, ← hrH, ← hcutMean, ← hfull, ← markedPoissonExp_const_mul]
  refine average_add_le hr (A := s * Fintype.card V) (B := Fintype.card V)
    (C := Fintype.card V + s) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n ρ u
    rw [abs_of_nonneg (mul_nonneg hs (bondOutVol_nonneg G π a b ρ u hr L)),
      bondOutVol_def, ite_eq_left hcut]
    have hr' (e) : 0 ≤ (bondNextState G π r a b L ρ u).2 e :=
      mul_nonneg (bondFreezeTime_nonneg G π a b L ρ u e) (hr e)
    exact mul_le_mul_of_nonneg_left ((bernExp_mono (isBias_rateBias hr')
      (g := fun _ => (Fintype.card V : ℝ)) (fun O => Nat.cast_le.mpr
        (openRank_le_card G _ O))).trans_eq (bernExp_const ..)) hs
  · intro n ρ u
    exact (abs_of_nonneg (hF _).1).le.trans (hF _).2
  · intro n ρ u
    have hr' (e) : 0 ≤ bondFreezeTime G π a b L ρ u e * r e :=
      mul_nonneg (bondFreezeTime_nonneg G π a b L ρ u e) (hr e)
    refine (abs_bernExp_le (isBias_rateBias hr') (g := fun _ => Fintype.card V + s)
      (fun Y => ?_)).trans_eq (bernExp_const ..)
    rw [abs_of_nonneg (hH _)]
    exact add_le_add_left (hF _).2 _
  · exact fun _ ρ => measurable_const.mul ((measurable_bondOutVol G π a b (r := r) ρ).comp
      (measurable_const.prodMk measurable_id))
  · exact fun _ ρ => (measurable_of_countable F).comp (measurable_cut ρ _)
  · intro _ ρ
    simpa only [FreezeStep.test_univ, List.nil_append] using
      FreezeStep.measurable_test_append (fun _ => H) G π a b r L univ [] ρ
  · intro n ρ u
    rw [bondOutVol_def, ite_eq_left hcut]
    exact conditional_payment G π a b hr (List.ofFn fun k => (ρ k, u k)) L

end Short

end Percolation.Influence.BondExponent
