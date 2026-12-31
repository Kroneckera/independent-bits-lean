/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Percolation.Undecidability.Compactness.Face.Approximation

/-!
# Quantitative approximation by laws on a zero face

Pinning small biases makes the forbidden mass exactly zero, with an explicit bound
on the change in total variation.
See `GUIDE.md` §10, approximation of terminal laws.
-/

@[expose] public section

open BernoulliCube Finset Filter PosetLaws.Laws PosetLaws
open scoped Percolation.Partitions Topology

namespace Percolation

section Rate

variable (T : Type*) [Fintype T]

omit [Fintype T] in
/-- **Pinning step.** If `y ∈ randomRankLaws T k N` (`N ≥ 1`) has `lawProb y E < 2 ^ (-N)`, then
fixing every random coordinate with `min (p e) (1 - p e) ≤ (lawProb y E) ^ (1 / N)` to its more
probable endpoint produces `y' ∈ randomRankLaws T k N ∩ zeroFace E` with
`tvDist y y' ≤ N * (lawProb y E) ^ (1 / N)`. -/
theorem exists_mem_randomRankLaws_zeroFace_tvDist_le [Finite T] (k : ℕ) {N : ℕ} (hN : 0 < N)
    (E : Set (Setoid T)) {y : Setoid T → ℝ} (hy : y ∈ randomRankLaws T k N)
    (hη : lawProb y E < (2 : ℝ)⁻¹ ^ N) :
    ∃ y' ∈ randomRankLaws T k N, y' ∈ zeroFace E ∧
      tvDist y y' ≤ (N : ℝ) * (lawProb y E) ^ ((N : ℝ)⁻¹) := by
  classical
  let _ := Fintype.ofFinite T
  obtain ⟨n₁, m, G, p, hG, hp, hcard, rfl⟩ := hy
  set η : ℝ := lawProb (G.termLaw Sum.inl p) E with hηdef
  have hη0 : 0 ≤ η := lawProb_nonneg (fun π => G.termLaw_nonneg _ hp π) E
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hη1 : η < 1 :=
    lt_of_lt_of_le hη ((pow_le_of_le_one (by norm_num) (by norm_num) hN.ne').trans (by norm_num))
  set θ : ℝ := η ^ ((N : ℝ)⁻¹) with hθdef
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg hη0 _
  have hθhalf : θ < 1 / 2 := by
    have h1 : η ^ ((N : ℝ)⁻¹) < ((2 : ℝ)⁻¹ ^ N) ^ ((N : ℝ)⁻¹) :=
      Real.rpow_lt_rpow hη0 hη (inv_pos.2 hNpos)
    have h2 : ((2 : ℝ)⁻¹ ^ N) ^ ((N : ℝ)⁻¹) = 2⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        mul_inv_cancel₀ hNpos.ne', Real.rpow_one]
    rw [hθdef]
    rw [h2] at h1
    norm_num at h1 ⊢
    linarith
  -- the pinned bias: an edge whose more probable endpoint is within `θ` is set to that endpoint
  set p' : Fin m → ℝ := fun e =>
    if min (p e) (1 - p e) ≤ θ then (if p e ≤ 1 / 2 then 0 else 1) else p e with hp'def
  have hflip : ∀ e, min (p e) (1 - p e) ≤ θ → p' e = if p e ≤ 1 / 2 then 0 else 1 := by
    intro e he
    rw [hp'def]
    exact ite_eq_left he
  have hnoflip : ∀ e, ¬ min (p e) (1 - p e) ≤ θ → p' e = p e := by
    intro e he
    rw [hp'def]
    exact ite_eq_right he
  have hp'bias : IsBias p' := by
    intro e
    by_cases he : min (p e) (1 - p e) ≤ θ
    · rw [hflip e he]
      by_cases h2 : p e ≤ 1 / 2
      · rw [ite_eq_left h2]
        norm_num
      · rw [ite_eq_right h2]
        norm_num
    · rw [hnoflip e he]
      exact hp e
  have hsub : randomEdges p' ⊆ randomEdges p := by
    intro e he
    rw [mem_randomEdges] at he ⊢
    by_cases hf : min (p e) (1 - p e) ≤ θ
    · rw [hflip e hf] at he
      split_ifs at he <;> norm_num at he
    · rw [hnoflip e hf] at he
      exact he
  have hcard' : (randomEdges p').card ≤ N := (Finset.card_le_card hsub).trans hcard
  have hbound : ∀ e, |p e - p' e| ≤ θ := by
    intro e
    by_cases he : min (p e) (1 - p e) ≤ θ
    · rw [hflip e he]
      have hpe := hp e
      by_cases h2 : p e ≤ 1 / 2
      · rw [ite_eq_left h2, sub_zero, abs_of_nonneg hpe.1]
        rw [min_eq_left (show p e ≤ 1 - p e by linarith)] at he
        exact he
      · rw [ite_eq_right h2, abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ 1 - p e by linarith)]
        rw [min_eq_right (show 1 - p e ≤ p e by linarith)] at he
        linarith
    · rw [hnoflip e he, sub_self, abs_zero]
      exact hθ0
  have hout : ∀ e, e ∉ randomEdges p → p' e = p e := by
    intro e he
    have hpe : p e = 0 ∨ p e = 1 := by
      by_contra hc
      rw [not_or] at hc
      exact he (mem_randomEdges.2 hc)
    rcases hpe with h0 | h0
    · have hmin : min (p e) (1 - p e) ≤ θ := by rw [h0]; simp [hθ0]
      rw [hflip e hmin, h0]
      norm_num
    · have hmin : min (p e) (1 - p e) ≤ θ := by rw [h0]; simp [hθ0]
      rw [hflip e hmin, h0]
      norm_num
  have htvsum : ∑ e, |p e - p' e| ≤ (randomEdges p).card * θ := by
    calc ∑ e, |p e - p' e| = ∑ e ∈ randomEdges p, |p e - p' e| := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
          rw [hout e he, sub_self, abs_zero]
      _ ≤ ∑ e ∈ randomEdges p, θ := Finset.sum_le_sum fun e _ => hbound e
      _ = (randomEdges p).card * θ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- `θ ^ #random ≥ η`, since `#random ≤ N` and `η ≤ 1`
  have hclaim : η ≤ θ ^ (randomEdges p).card := by
    rcases hη0.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact pow_nonneg hθ0 _
    · have hexp : θ ^ (randomEdges p).card = η ^ ((N : ℝ)⁻¹ * ((randomEdges p).card : ℝ)) := by
        rw [hθdef, ← Real.rpow_natCast, ← Real.rpow_mul hη0]
      have hle1 : (N : ℝ)⁻¹ * ((randomEdges p).card : ℝ) ≤ 1 := by
        rw [inv_mul_le_iff₀ hNpos, mul_one]
        exact_mod_cast hcard
      rw [hexp]
      calc η = η ^ (1 : ℝ) := (Real.rpow_one η).symm
        _ ≤ η ^ ((N : ℝ)⁻¹ * ((randomEdges p).card : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge' hη0 hη1.le (by positivity) hle1
  -- the key claim: the pinned law gives no weight to the event `E`
  have hK : ∀ ω : Fin m → Bool, G.termPartition Sum.inl ω ∈ E → bernWeight p' ω = 0 := by
    intro ω hω
    have hK1 : bernWeight p ω ≤ η := by
      have h1 : bernWeight p ω ≤ G.termLaw Sum.inl p (G.termPartition Sum.inl ω) := by
        rw [Network.termLaw_apply, bernProb_setOf_eq_sum]
        exact Finset.single_le_sum (f := fun x => bernWeight p x)
          (fun x _ => bernWeight_nonneg hp x) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      have h2 : G.termLaw Sum.inl p (G.termPartition Sum.inl ω) ≤ η := by
        rw [hηdef, lawProb_def]
        have h3 := Finset.single_le_sum (f := fun π => E.indicator (G.termLaw Sum.inl p) π)
          (fun π _ => Set.indicator_nonneg (fun π' _ => G.termLaw_nonneg _ hp π') π)
          (Finset.mem_univ (G.termPartition Sum.inl ω))
        simpa [Set.indicator_of_mem hω] using h3
      exact h1.trans h2
    by_contra hne
    have hfac : ∀ e, (if ω e then p' e else 1 - p' e) ≠ 0 := by
      intro e he
      apply hne
      unfold bernWeight
      exact Finset.prod_eq_zero (Finset.mem_univ e) he
    -- an edge off the random ones keeps its weight `1`
    have ha : ∀ e, e ∉ randomEdges p → (if ω e then p e else 1 - p e) = 1 := by
      intro e he
      have h1 := hfac e
      rw [hout e he] at h1
      have hpe : p e = 0 ∨ p e = 1 := by
        by_contra hc
        rw [not_or] at hc
        exact he (mem_randomEdges.2 hc)
      rcases hpe with h0 | h0
      · rw [h0] at h1 ⊢
        by_cases hw : ω e = true <;> simp [hw] at h1 ⊢
      · rw [h0] at h1 ⊢
        by_cases hw : ω e = true <;> simp [hw] at h1 ⊢
    -- a random edge whose weight is at most `θ` is flipped against `ω`
    have hb : ∀ e ∈ randomEdges p, θ < (if ω e then p e else 1 - p e) := by
      intro e he
      by_contra hle
      rw [not_lt] at hle
      have hmin_le : min (p e) (1 - p e) ≤ (if ω e then p e else 1 - p e) := by
        split_ifs
        · exact min_le_left _ _
        · exact min_le_right _ _
      have hmin : min (p e) (1 - p e) ≤ θ := hmin_le.trans hle
      apply hfac e
      rw [hflip e hmin]
      by_cases h2 : p e ≤ 1 / 2
      · rw [ite_eq_left h2]
        by_cases hw : ω e = true
        · simp [hw]
        · have hw' : ω e = false := by simpa using hw
          simp [hw'] at hle
          exfalso
          linarith
      · rw [ite_eq_right h2]
        by_cases hw : ω e = true
        · simp [hw] at hle
          exfalso
          linarith
        · simp [hw]
    have hprod : bernWeight p ω = ∏ e ∈ randomEdges p, (if ω e then p e else 1 - p e) := by
      unfold bernWeight
      exact (Finset.prod_subset (Finset.subset_univ _) fun e _ he => ha e he).symm
    rcases (randomEdges p).eq_empty_or_nonempty with hR | hR
    · rw [hR, Finset.prod_empty] at hprod
      linarith
    · rcases hθ0.eq_or_lt with hθz | hθp
      · have hpos : 0 < ∏ e ∈ randomEdges p, (if ω e then p e else 1 - p e) :=
          Finset.prod_pos fun e he => lt_of_le_of_lt hθ0 (hb e he)
        rw [← hθz, zero_pow (Finset.card_pos.2 hR).ne'] at hclaim
        linarith
      · have hlt := Finset.prod_lt_prod_of_nonempty₀ (f := fun _ => θ) (fun _ _ => hθp) hb hR
        rw [Finset.prod_const] at hlt
        linarith
  have hlaw0 : lawProb (G.termLaw Sum.inl p') E = 0 := by
    rw [lawProb_def]
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [Set.indicator_apply]
    split_ifs with hπ
    · rw [Network.termLaw_apply, bernProb_setOf_eq_sum]
      exact Finset.sum_eq_zero fun ω hω =>
        hK ω (by rw [(Finset.mem_filter.1 hω).2]; exact hπ)
    · rfl
  have hnn' : ∀ π, 0 ≤ G.termLaw Sum.inl p' π := fun π => G.termLaw_nonneg _ hp'bias π
  refine ⟨G.termLaw Sum.inl p', ⟨n₁, m, G, p', hG, hp'bias, hcard', rfl⟩,
    (mem_zeroFace_iff_lawProb_eq_zero hnn').2 hlaw0, ?_⟩
  calc tvDist (G.termLaw Sum.inl p) (G.termLaw Sum.inl p') ≤ ∑ e, |p e - p' e| :=
        G.tvDist_termLaw_le Sum.inl hp hp'bias
    _ ≤ (randomEdges p).card * θ := htvsum
    _ ≤ (N : ℝ) * θ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hθ0

omit [Fintype T] in
/-- **Pinning step** for `randomHyperLaws T N`. -/
theorem exists_mem_randomHyperLaws_zeroFace_tvDist_le [Finite T] {N : ℕ} (hN : 0 < N)
    (E : Set (Setoid T)) {y : Setoid T → ℝ} (hy : y ∈ randomHyperLaws T N)
    (hη : lawProb y E < (2 : ℝ)⁻¹ ^ N) :
    ∃ y' ∈ randomHyperLaws T N, y' ∈ zeroFace E ∧
      tvDist y y' ≤ (N : ℝ) * (lawProb y E) ^ ((N : ℝ)⁻¹) := by
  let _ := Fintype.ofFinite T
  rw [randomHyperLaws_eq_randomRankLaws N] at hy ⊢
  exact exists_mem_randomRankLaws_zeroFace_tvDist_le T _ hN E hy hη

/-- Euclidean distance is at most `√2` times total variation distance for probability vectors. -/
theorem sqrt_sum_sq_le_sqrt_two_mul_tvDist {P : Type*} [Fintype P] {μ ν : P → ℝ}
    (hμ : ∑ a, μ a = 1) (hν : ∑ a, ν a = 1) :
    √(∑ a, (μ a - ν a) ^ 2) ≤ √2 * tvDist μ ν := by
  have hsum0 : ∑ a, (μ a - ν a) = 0 := by rw [Finset.sum_sub_distrib, hμ, hν, sub_self]
  have habs : ∑ a, |μ a - ν a| = ∑ a, max (μ a - ν a) 0 + ∑ a, max (-(μ a - ν a)) 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (max_zero_add_max_neg_zero_eq_abs_self _).symm
  have hdiff : ∑ a, max (μ a - ν a) 0 - ∑ a, max (-(μ a - ν a)) 0 = 0 := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ a, (max (μ a - ν a) 0 - max (-(μ a - ν a)) 0) = ∑ a, (μ a - ν a) :=
          Finset.sum_congr rfl fun a _ => max_zero_sub_max_neg_zero_eq_self _
      _ = 0 := hsum0
  have hU0 : 0 ≤ ∑ a, max (μ a - ν a) 0 := Finset.sum_nonneg fun a _ => le_max_right _ _
  have hVU : ∑ a, max (-(μ a - ν a)) 0 = ∑ a, max (μ a - ν a) 0 := by linarith
  have htv : tvDist μ ν = ∑ a, max (μ a - ν a) 0 := by
    unfold tvDist
    rw [habs, hVU]
    ring
  have hsq : ∀ a, (μ a - ν a) ^ 2 = max (μ a - ν a) 0 ^ 2 + max (-(μ a - ν a)) 0 ^ 2 := by
    intro a
    rcases le_total 0 (μ a - ν a) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
      ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
      ring
  have hle : ∑ a, (μ a - ν a) ^ 2 ≤ 2 * (∑ a, max (μ a - ν a) 0) ^ 2 := by
    have h1 : ∑ a, max (μ a - ν a) 0 ^ 2 ≤ (∑ a, max (μ a - ν a) 0) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => le_max_right _ _
    have h2 : ∑ a, max (-(μ a - ν a)) 0 ^ 2 ≤ (∑ a, max (μ a - ν a) 0) ^ 2 := by
      rw [← hVU]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => le_max_right _ _
    calc ∑ a, (μ a - ν a) ^ 2
        = ∑ a, max (μ a - ν a) 0 ^ 2 + ∑ a, max (-(μ a - ν a)) 0 ^ 2 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => hsq a
      _ ≤ 2 * (∑ a, max (μ a - ν a) 0) ^ 2 := by linarith
  rw [htv]
  calc √(∑ a, (μ a - ν a) ^ 2) ≤ √(2 * (∑ a, max (μ a - ν a) 0) ^ 2) := Real.sqrt_le_sqrt hle
    _ = √2 * ∑ a, max (μ a - ν a) 0 := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hU0]

end Rate

section Near

variable (T : Type) [Fintype T]

/-- **First rate bound** for `rankLaws T k`: if `z ∈ closure (rankLaws T k)` has
`lawProb z E ≤ δ` with `0 < δ < 2 ^ (-(N + 1))` and `t > 0` satisfies `faceRateSq T N ≤ t`, then
there is `y' ∈ randomRankLaws T k N ∩ zeroFace E` with
`√(∑ π, (y' π - z π) ^ 2) ≤ √(2 * t) + √2 * N * (2 * δ) ^ (1 / N)`. -/
theorem exists_mem_randomRankLaws_zeroFace_near (k : ℕ) {N : ℕ} (hN : 0 < N)
    (E : Set (Setoid T)) {z : Setoid T → ℝ} (hz : z ∈ closure (rankLaws T k))
    {t δ : ℝ} (ht0 : 0 < t) (ht : faceRateSq T N ≤ t) (hδ0 : 0 < δ)
    (hδ : δ < (2 : ℝ)⁻¹ ^ (N + 1)) (hzE : lawProb z E ≤ δ) :
    ∃ y' ∈ randomRankLaws T k N, y' ∈ zeroFace E ∧
      √(∑ π, (y' π - z π) ^ 2) ≤ √(2 * t) + √2 * (N : ℝ) * (2 * δ) ^ ((N : ℝ)⁻¹) := by
  let κ : ℝ := t / δ
  have hκ : 0 < κ := div_pos ht0 hδ0
  let g : (Setoid T → ℝ) → ℝ := fun μ => -(∑ π, (μ π - z π) ^ 2) - κ * lawProb μ E
  have hgc : Continuous g := by
    have hc1 : Continuous fun μ : Setoid T → ℝ => -(∑ π, (μ π - z π) ^ 2) := by fun_prop
    exact hc1.sub (continuous_const.mul (continuous_lawProb E))
  have hgsc : IsSemiconvexOn 2 g (simplex (Setoid T)) :=
    isSemiconvexOn_neg_sq_sub_lawProb (convex_simplex (Setoid T)) z κ E
  obtain ⟨y, hy, hgy⟩ := exists_mem_randomRankLaws_semiconvex T (by norm_num : (0 : ℝ) ≤ 2) hgc hgsc
    k hN hz
  have hgz : g z = -(κ * lawProb z E) := by simp [g]
  have h2t : ∑ π, (y π - z π) ^ 2 + κ * lawProb y E ≤ 2 * t := by
    have hκz : κ * lawProb z E ≤ t := by
      calc κ * lawProb z E ≤ κ * δ := mul_le_mul_of_nonneg_left hzE hκ.le
        _ = t := div_mul_cancel₀ t hδ0.ne'
    have hface : (2 : ℝ) / 2 * faceRateSq T N ≤ t := by simpa using ht
    have hy0 := hgy
    simp only [g, hgz] at hy0
    linarith
  have hy_nonneg : ∀ π, 0 ≤ y π := (randomRankLaws_subset_simplex k N hy).1
  have hy_sum : ∑ π, y π = 1 := (randomRankLaws_subset_simplex k N hy).2
  have hprob_nn : 0 ≤ lawProb y E := lawProb_nonneg hy_nonneg E
  have hdist_y : ∑ π, (y π - z π) ^ 2 ≤ 2 * t := by
    exact (le_add_of_nonneg_right (mul_nonneg hκ.le hprob_nn)).trans h2t
  have hprob_y : lawProb y E ≤ 2 * δ := by
    have hsum_nn : 0 ≤ ∑ π, (y π - z π) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := (le_add_of_nonneg_left hsum_nn).trans h2t
    rw [show κ = t / δ from rfl, div_mul_eq_mul_div, div_le_iff₀ hδ0] at this
    exact le_of_mul_le_mul_left (by linarith only [this]) ht0
  have hprob_lt : lawProb y E < (2 : ℝ)⁻¹ ^ N := by
    have h2 : 2 * δ < (2 : ℝ)⁻¹ ^ N := by
      have hpow : (2 : ℝ) * (2 : ℝ)⁻¹ ^ (N + 1) = (2 : ℝ)⁻¹ ^ N := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
      linarith [mul_lt_mul_of_pos_left hδ (by norm_num : (0 : ℝ) < 2)]
    exact hprob_y.trans_lt h2
  obtain ⟨y', hy', hy'E, htv⟩ := exists_mem_randomRankLaws_zeroFace_tvDist_le T k hN E hy hprob_lt
  refine ⟨y', hy', hy'E, ?_⟩
  have htri : √(∑ π, (y' π - z π) ^ 2) ≤ √(∑ π, (y π - z π) ^ 2) + √(∑ π, (y' π - y π) ^ 2) := by
    let e : (Setoid T → ℝ) → EuclideanSpace ℝ (Setoid T) := WithLp.toLp 2
    simpa only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs, e, WithLp.ofLp_toLp, add_comm]
      using dist_triangle (e y') (e y) (e z)
  have hy'y : √(∑ π, (y' π - y π) ^ 2) ≤ √2 * tvDist y y' := by
    rw [tvDist_comm]
    exact sqrt_sum_sq_le_sqrt_two_mul_tvDist (randomRankLaws_subset_simplex k N hy').2 hy_sum
  have hrpow : (lawProb y E) ^ ((N : ℝ)⁻¹) ≤ (2 * δ) ^ ((N : ℝ)⁻¹) :=
    Real.rpow_le_rpow hprob_nn hprob_y (by positivity)
  calc √(∑ π, (y' π - z π) ^ 2)
      ≤ √(∑ π, (y π - z π) ^ 2) + √(∑ π, (y' π - y π) ^ 2) := htri
    _ ≤ √(2 * t) + √2 * tvDist y y' := add_le_add (Real.sqrt_le_sqrt hdist_y) hy'y
    _ ≤ √(2 * t) + √2 * ((N : ℝ) * (lawProb y E) ^ ((N : ℝ)⁻¹)) := by
        gcongr
    _ ≤ √(2 * t) + √2 * (N : ℝ) * (2 * δ) ^ ((N : ℝ)⁻¹) := by
        rw [mul_assoc]
        gcongr

/-- **First rate bound** for `bondLaws T` (specialization `k = 2`). -/
theorem exists_mem_bondLaws_zeroFace_near {N : ℕ} (hN : 0 < N) (E : Set (Setoid T))
    {z : Setoid T → ℝ} (hz : z ∈ bondClosure T) {t δ : ℝ} (ht0 : 0 < t)
    (ht : faceRateSq T N ≤ t) (hδ0 : 0 < δ) (hδ : δ < (2 : ℝ)⁻¹ ^ (N + 1))
    (hzE : lawProb z E ≤ δ) :
    ∃ y' ∈ bondLaws T, y' ∈ zeroFace E ∧
      √(∑ π, (y' π - z π) ^ 2) ≤ √(2 * t) + √2 * (N : ℝ) * (2 * δ) ^ ((N : ℝ)⁻¹) := by
  rw [bondClosure, ← rankLaws_two] at hz
  obtain ⟨y', hy', hy'E, hdist⟩ :=
    exists_mem_randomRankLaws_zeroFace_near T 2 hN E hz ht0 ht hδ0 hδ hzE
  exact ⟨y', randomRankLaws_subset_rankLaws T 2 N hy', hy'E, hdist⟩

end Near

end Percolation
