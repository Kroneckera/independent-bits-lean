/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Giant.Merger.ReserveBound
public import Percolation.Giant.Merger.WeightedGap

/-!
# The merger Poincaré inequality at finite rates

Maximize the weighted gap on the box below the prescribed rates, ignoring loops. The reserve
bound selects a positive-rate bond on which Cauchy–Schwarz pays for the change of mean.
The left derivative at the maximum is nonnegative, so the gap is no larger than the gap
after contracting this bond. Induction on the number of vertices finishes the argument.
See `GUIDE.md` §8.
-/

@[expose] public section

open BernoulliCube Finset Function Filter

namespace Percolation.Network

variable {V E : Type*} [Finite V] [Fintype E] [DecidableEq E]
  {G : Network V E} {r : E → ℝ}

/-! ### Reduction to a maximum with no positive-rate loops -/

omit [Finite V] [Fintype E] [DecidableEq E] in
private theorem conn_le_of_agree (G : Network V E) {ω ω' : E → Bool}
    (h : ∀ e, 1 < #(G.members e) → ω e = ω' e) : G.conn ω ≤ G.conn ω' := by
  refine Setoid.eqvGen_le fun x y ⟨e, he, hx, hy⟩ => ?_
  rcases eq_or_ne x y with rfl | hxy
  · exact (G.conn ω').refl' _
  · rw [h e (one_lt_card.2 ⟨x, hx, y, hy, hxy⟩)] at he
    exact conn_of_mem_members he hx hy

private theorem weightedGap_congr (hG : G.IsBond) (F : Setoid V → ℝ) {s : E → ℝ}
    (h : ∀ e, 1 < #(G.members e) → r e = s e) : G.weightedGap F r = G.weightedGap F s := by
  classical
  have hmean (f : Setoid V → ℝ) : bernExp (rateBias r) (fun ω => f (G.conn ω)) =
      bernExp (rateBias s) (fun ω => f (G.conn ω)) := by
    refine bernExp_congr_bias (s := {e | 1 < #(G.members e)}) ?_ fun e he => ?_
    · intro ω ω' hω
      exact congrArg f (le_antisymm (G.conn_le_of_agree hω)
        (G.conn_le_of_agree fun e he => (hω e he).symm))
    · rw [rateBias_apply, rateBias_apply, h e he]
  have henergy (π : Setoid V) : G.weightedMergerEnergy F r π = G.weightedMergerEnergy F s π := by
    refine sum_congr rfl fun P hP => ?_
    have hR : G.crossingRate r π P = G.crossingRate s π P := by
      refine sum_congr rfl fun e he => h e ?_
      rw [hG.card_eq_two_of_crosses (Setoid.mem_classPairs.1 hP) (mem_filter.1 he).2]
      exact one_lt_two
    rw [hR]
  rw [weightedGap, weightedGap, bernCov, bernCov, hmean (fun π => F π * F π), hmean F,
    hmean (G.weightedMergerEnergy F r), funext henergy]

private theorem exists_weightedGap_max (hG : G.IsBond) (F : Setoid V → ℝ) (hr : ∀ e, 0 ≤ r e) :
    ∃ s : E → ℝ, (∀ e, 0 ≤ s e) ∧ (∀ e, 0 < s e → 1 < #(G.members e)) ∧
      G.weightedGap F r ≤ G.weightedGap F s ∧ IsMaxOn (G.weightedGap F) (Set.Icc 0 s) s := by
  let b : E → ℝ := fun e => if 1 < #(G.members e) then r e else 0
  have hb : 0 ≤ b := fun e => by
    dsimp only [b, Pi.zero_apply]
    split
    · exact hr e
    · exact le_rfl
  have heq : G.weightedGap F r = G.weightedGap F b :=
    weightedGap_congr hG F fun _ he => (ite_eq_left he).symm
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hb)
    (G.continuous_weightedGap F).continuousOn
  have hm := eventually_principal.1 hmax
  refine ⟨s, hs.1, ?_, heq.trans_le (hm b ⟨hb, le_rfl⟩), eventually_principal.2 ?_⟩
  · intro e he
    by_contra hn
    exact he.not_ge ((hs.2 e).trans_eq (ite_eq_right hn))
  · exact fun t ht => hm t ⟨ht.1, ht.2.trans hs.2⟩

/-! ### Choosing one bond by its expected inverse marginal cost -/

private noncomputable def inverseMarginal (R : ℝ) : ℝ :=
  if 0 < R then (poincareC⁻¹ * poincareG R)⁻¹ else 0

private theorem marginal_pos (R : ℝ) : 0 < poincareC⁻¹ * poincareG R :=
  mul_pos (inv_pos.2 poincareC_pos) (poincareG_pos _)

private theorem inverseMarginal_nonneg (R : ℝ) : 0 ≤ inverseMarginal R := by
  unfold inverseMarginal
  split
  · exact inv_nonneg.2 (marginal_pos R).le
  · exact le_rfl

omit [DecidableEq E] in
private theorem sum_inverseMarginal (hG : G.IsBond) (r : E → ℝ) (π : Setoid V) :
    (∑ e, r e * inverseMarginal (G.edgeCrossingRate r π e)) =
      ∑ P ∈ π.classPairs, if 0 < G.crossingRate r π P then
        G.crossingRate r π P / (poincareC⁻¹ * poincareG (G.crossingRate r π P)) else 0 := by
  have h := hG.sum_crossingRate_mul r π (fun P => inverseMarginal (G.crossingRate r π P))
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine sum_congr rfl fun e _ => ?_
    unfold edgeCrossingRate
    split
    · rfl
    · rw [inverseMarginal, ite_eq_right (lt_irrefl _)]
  · simp only [inverseMarginal, mul_ite, mul_zero, div_eq_mul_inv]

omit [DecidableEq E] in
private theorem exists_le_of_weighted_sum {A : E → ℝ} {c : ℝ} (hr : ∀ e, 0 ≤ r e)
    (hne : r ≠ 0) (h : ∑ e, r e * A e ≤ c * ∑ e, r e) : ∃ e, 0 < r e ∧ A e ≤ c := by
  by_contra! hgt
  rw [mul_comm, sum_mul] at h
  refine h.not_gt (sum_lt_sum (fun e _ => ?_) ?_)
  · rcases (hr e).eq_or_lt with he | he
    · rw [← he, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hgt e he).le he.le
  · obtain ⟨e, he⟩ := Function.ne_iff.1 hne
    have he' : 0 < r e := (hr e).lt_of_ne (Ne.symm he)
    exact ⟨e, mem_univ _, mul_lt_mul_of_pos_left (hgt e he') he'⟩

private theorem exists_affordable_bond (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (hne : r ≠ 0) :
    ∃ e, 0 < r e ∧ bernExp (rateBias r) (fun ω =>
      inverseMarginal (G.edgeCrossingRate r (G.conn ω) e)) ≤ (10 : ℝ) ^ 6 := by
  refine exists_le_of_weighted_sum hr hne ?_
  have h := bernExp_sum_crossingRate_div_deriv_le hG hr
  simp only [← sum_inverseMarginal hG r, bernExp_finset_sum, bernExp_const_mul] at h
  exact h

/-! ### The squared change of mean is covered by the marginal energy -/

private theorem conn_update_of_rate_nonpos (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) {e : E}
    (he : 0 < r e) (ω : E → Bool) (hR : ¬0 < G.edgeCrossingRate r (G.conn ω) e) :
    G.conn (update ω e true) = G.conn ω := by
  classical
  refine G.conn_update_true_of_conn fun x hx y hy => ?_
  by_contra hxy
  obtain ⟨P, hP, hc⟩ := (G.exists_crosses_iff (G.conn ω) e).2 ⟨x, hx, y, hy, hxy⟩
  apply hR
  rw [hG.edgeCrossingRate_eq r hP hc]
  exact he.trans_le (single_le_sum (fun f _ => hr f) (mem_filter.2 ⟨mem_univ _, hc⟩))

private theorem sq_mean_change_le (hG : G.IsBond) (F : Setoid V → ℝ) (hr : ∀ e, 0 ≤ r e)
    {e : E} (he : 0 < r e) (hcost : bernExp (rateBias r) (fun ω =>
      inverseMarginal (G.edgeCrossingRate r (G.conn ω) e)) ≤ (10 : ℝ) ^ 6) :
    let g := fun ω => F (G.conn (update ω e true)) - F (G.conn ω)
    (bernExp (rateBias r) g) ^ 2 ≤ (10 : ℝ) ^ 6 * bernExp (rateBias r) (fun ω =>
      poincareC⁻¹ * poincareG (G.edgeCrossingRate r (G.conn ω) e) * g ω ^ 2) := by
  intro g
  have hp := isBias_rateBias hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcost
    (bernExp_nonneg hp fun ω => mul_nonneg (marginal_pos _).le (sq_nonneg (g ω))))
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun ω _ => mul_nonneg (bernWeight_nonneg hp ω) (inverseMarginal_nonneg _))
    (fun ω _ => mul_nonneg (bernWeight_nonneg hp ω)
      (mul_nonneg (marginal_pos _).le (sq_nonneg _))) fun ω _ => ?_
  rw [mul_pow, mul_mul_mul_comm, ← sq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [inverseMarginal]
  split
  · rw [← mul_assoc, inv_mul_cancel₀ (marginal_pos _).ne', one_mul]
  · rename_i hn
    rw [zero_mul, show g ω = 0 by
      unfold g
      rw [conn_update_of_rate_nonpos hG hr he ω hn, sub_self], sq, zero_mul]

/-! ### Maximum principle and contraction -/

private theorem nonneg_deriv_at_right_endpoint {f : ℝ → ℝ} {x d : ℝ} (hx : 0 < x)
    (hd : HasDerivAt f d x) (hmax : ∀ t ∈ Set.Icc 0 x, f t ≤ f x) : 0 ≤ d := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.1 hd).1 ?_
  filter_upwards [Icc_mem_nhdsLT hx] with t ht
  rw [slope_comm, slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hmax t ht)) (sub_nonneg.2 ht.2)

private theorem weightedGap_le_contraction {W : Type*} [Finite W] [DecidableEq W]
    (hG : G.IsBond) (F : Setoid V → ℝ) (hr : ∀ e, 0 ≤ r e)
    (hmax : IsMaxOn (G.weightedGap F) (Set.Icc 0 r) r) {e : E} (he : 0 < r e)
    (hcost : bernExp (rateBias r) (fun ω =>
      inverseMarginal (G.edgeCrossingRate r (G.conn ω) e)) ≤ (10 : ℝ) ^ 6)
    {q : V → W} (hq : Surjective q) (hker : Setoid.ker q = Setoid.block (G.members e : Set V)) :
    G.weightedGap F r ≤ (G.map q).weightedGap (fun π => F (π.comap q)) r := by
  have hd := hG.hasDerivAt_weightedGap_update F r e hq hker
  have hnonneg := nonneg_deriv_at_right_endpoint he hd fun t ht => by
    rw [update_eq_self]
    exact eventually_principal.1 hmax _
      ⟨le_update_iff.2 ⟨ht.1, fun i _ => hr i⟩, update_le_self_iff.2 ht.2⟩
  exact sub_nonneg.1 ((le_add_iff_nonneg_left _).1
    ((sq_mean_change_le hG F hr he hcost).trans (sub_nonneg.1 hnonneg)))

/-- The reserve-weighted gap is nonpositive for every bond network and nonnegative rates. -/
theorem IsBond.weightedGap_nonpos (hG : G.IsBond) (hr : ∀ e, 0 ≤ r e) (F : Setoid V → ℝ) :
    G.weightedGap F r ≤ 0 := by
  classical
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V r with
  | ind n ih =>
    obtain ⟨s, hs, hcard, hle, hmax⟩ := exists_weightedGap_max hG F hr
    refine hle.trans ?_
    by_cases hz : s = 0
    · rw [hz, weightedGap_zero]
    obtain ⟨e, he, hcost⟩ := exists_affordable_bond hG hs hz
    let π := Setoid.block (G.members e : Set V)
    let q := Quotient.mk π
    have hq : Surjective q := Quotient.mk_surjective
    have hlt : Nat.card (Quotient π) < Nat.card V := by
      let _ := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_lt_of_surjective_not_injective q hq fun hinj => ?_
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (hcard e he)
      exact huv (hinj (Quotient.sound (Setoid.block_rel.2 (.inr ⟨hu, hv⟩))))
    refine (weightedGap_le_contraction hG F hs hmax he hcost hq (Setoid.ker_mk_eq π)).trans ?_
    exact ih _ (hlt.trans_eq hn) (isBond_map hG q) hs _ rfl

/-- **Merger Poincaré inequality in rate form.** Only pairs of clusters with positive
crossing rate contribute, each with one squared increment of the partition observable. -/
theorem IsBond.bernCov_le_mergerEnergy_rateBias (hG : G.IsBond) {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (F : Setoid V → ℝ) :
    bernCov (rateBias r) (fun ω => F (G.conn ω)) (fun ω => F (G.conn ω)) ≤
      (10 : ℝ) ^ 6 * bernExp (rateBias r) (fun ω =>
        ∑ P ∈ (G.conn ω).classPairs, if 0 < G.crossingRate r (G.conn ω) P then
          (F ((G.conn ω).mergePair P) - F (G.conn ω)) ^ 2 else 0) := by
  refine (sub_nonpos.1 (hG.weightedGap_nonpos hr F)).trans (mul_le_mul_of_nonneg_left
    (bernExp_mono (isBias_rateBias hr) fun ω => sum_le_sum fun P _ => ?_) (by positivity))
  rcases (G.crossingRate_nonneg hr (G.conn ω) P).eq_or_lt with h | h
  · rw [← h, poincareF_zero, zero_mul, ite_eq_right (lt_irrefl _)]
  · rw [ite_eq_left h]
    exact mul_le_of_le_one_left (sq_nonneg _) (poincareF_mem h.le).2

end Percolation.Network
