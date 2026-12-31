/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.ArmEvent
public import Percolation.Undecidability.Chain.Witness.MassLimits

/-!
# The leading arm coefficient

Factor the contribution of one break over the six probes. An optional weak hit
records the distinction between the ordinary and primed readings. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

variable {k : ℕ} {r q : ℝ} (cfg : SpokeParams k)

/-- A screen allowed on `S` pays the reciprocal of its miss probability on `S`. -/
noncomputable def armFactor (q : ℝ) (T : Finset (Fin 2)) (S : Finset (Fin (k + 1))) : ℝ :=
  ∏ sc ∈ T, (∏ w ∈ S, witnessScreenMiss q cfg.v sc w)⁻¹

private theorem arm_screens (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (S : Finset (Fin (k + 1))) (T : Finset (Fin 2)) (j : Option (Fin 4)) :
    (∏ sc : Fin 2, bernProb (fun w => spokeOnlyBias r q cfg (screenProbe sc, w))
      {sp | armSpec S T j (screenProbe sc) sp}) =
    (witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1) *
      armFactor cfg q T S := by
  have h (sc : Fin 2) :
      bernProb (fun w => spokeOnlyBias r q cfg (screenProbe sc, w))
        {sp | armSpec S T j (screenProbe sc) sp} =
      witnessScreenMissProd k q cfg.v sc *
        if sc ∈ T then (∏ w ∈ S, witnessScreenMiss q cfg.v sc w)⁻¹ else 1 := by
    by_cases hsc : sc ∈ T
    · have e : {sp | armSpec S T j (screenProbe sc) sp} = {sp | ∀ w ∈ Sᶜ, sp w = false} := by
        ext sp
        simp [armSpec, screenProbe, hsc]
      have hne : (∏ w ∈ S, witnessScreenMiss q cfg.v sc w) ≠ 0 :=
        (prod_pos fun w _ => (sq_pos_of_pos hq0).trans_le
          (witnessScreenMiss_bounds hq0 (by linarith only [hq1]) cfg.hv sc w).1).ne'
      rw [e, bernProb_forall_mem_false, ite_eq_left hsc, witnessScreenMissProd,
        ← prod_mul_prod_compl S, mul_comm _ (∏ _ ∈ Sᶜ, _), mul_inv_cancel_right₀ hne]
      exact prod_congr rfl fun w _ => spokeOnlyBias_screen_eq r q cfg sc w
    · have e : {sp | armSpec S T j (screenProbe sc) sp} =
          {sp | ∀ w ∈ (univ : Finset (Fin (k + 1))), sp w = false} := by
        ext sp
        simp only [Set.mem_ofPred_eq, mem_univ, forall_const]
        exact ⟨fun ⟨ha, hb⟩ w => if hw : w ∈ S then hb hsc w hw else ha w hw,
          fun h => ⟨fun w _ => h w, fun _ w _ => h w⟩⟩
      rw [e, bernProb_forall_mem_false, ite_eq_right hsc, mul_one, witnessScreenMissProd]
      exact prod_congr rfl fun w _ => spokeOnlyBias_screen_eq r q cfg sc w
  simp_rw [h]
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, Fin.prod_univ_two, armFactor]

/-- The factor for an optional required hit. No required hit gives the empty product. -/
noncomputable def armWeight (j : Option (Fin 4)) (f : Fin 4 → ℝ) : ℝ :=
  match j with
  | none => 1
  | some i => f i

/-- The normalized probability of hitting `S` but not its complement. -/
noncomputable def armRate (r q : ℝ) (S : Finset (Fin (k + 1))) (i : Fin 4) : ℝ :=
  bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
    {sp | (∃ w ∈ S, sp w = true) ∧ ∀ w ∉ S, sp w = false} /
    (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i)

private theorem arm_weak (hr : 0 < r)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1)
    (S : Finset (Fin (k + 1))) (T : Finset (Fin 2)) (j : Option (Fin 4)) :
    (∏ i : Fin 4, bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
      {sp | armSpec S T j (weakProbe i) sp}) =
    (∏ i : Fin 4, witnessWeakMissProd r q cfg i) *
      armWeight j (fun _ => (k * r) ^ 4) * armWeight j (armRate cfg r q S) := by
  let f (i : Fin 4) := bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
    {sp | armSpec S T j (weakProbe i) sp}
  have he (i) (hi : j ≠ some i) : f i = witnessWeakMissProd r q cfg i := by
    have e : {sp | armSpec S T j (weakProbe i) sp} =
        {sp | ∀ w ∈ (univ : Finset (Fin (k + 1))), sp w = false} := by
      ext sp
      simp [armSpec_weak, hi]
    unfold f
    rw [e, bernProb_forall_mem_false, witnessWeakMissProd]
  change (∏ i, f i) = _
  cases j with
  | none =>
    rw [armWeight, armWeight, mul_one, mul_one]
    exact prod_congr rfl fun i _ => he i (by simp)
  | some i =>
    have hrest : (∏ a ∈ univ.erase i, f a) = ∏ a ∈ univ.erase i, witnessWeakMissProd r q cfg a :=
      prod_congr rfl fun a ha => he a (by simpa only [ne_eq, Option.some.injEq] using
        (mem_erase.mp ha).1.symm)
    have hQ : 0 < witnessWeakMissProd r q cfg i :=
      prod_pos fun w _ => sub_pos.mpr (hp (weakProbe i) w).2
    have hscale : 0 < (k * r) ^ 4 := pow_pos (mul_pos (Nat.cast_pos.mpr cfg.hk) hr) 4
    have hfi : f i = ((k * r) ^ 4 * witnessWeakMissProd r q cfg i) * armRate cfg r q S i := by
      rw [armRate, mul_div_cancel₀ _ (mul_pos hscale hQ).ne']
      simp only [f, armSpec_weak, ↓reduceIte]
    rw [← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (witnessWeakMissProd r q cfg) (mem_univ i), hrest, hfi,
      armWeight, armWeight]
    ring

/-- Exact coefficient of the one-break layer for either arm and either choice of priming. -/
theorem arm_one_layer (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hr : 0 < r)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1)
    (d : Bool) (T : Finset (Fin 2)) (j : Option (Fin 4)) :
    ∑ b ∈ univ.filter (fun b : Fin k → Bool => numBreaks b = 1),
      bernWeight (fun _ : Fin k => 1 - r) b * bernProb (spokeOnlyBias r q cfg)
        {s | spokePathPart k b (fun p w => s (p, w)) ∈ armEvent d T j} =
      (1 - r) ^ (k - 1) * r * witnessAllMissProd r q cfg *
        armWeight j (fun _ => (k * r) ^ 4) * ∑ z : Fin k,
          armWeight j (armRate cfg r q (armZone d z)) * armFactor cfg q T (armZone d z) := by
  rw [sum_spine_numBreaks_eq_one, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have hs : {s : Fin 6 × Fin (k + 1) → Bool |
      spokePathPart k (spineOneBreak z) (fun p w => s (p, w)) ∈ armEvent d T j} =
      {s | ∀ p, armSpec (armZone d z) T j p (fun w => s (p, w))} :=
    Set.ext fun s => arm_one_break d z (fun p w => s (p, w)) T j
  rw [bernWeight_spine_eq, numBreaks_spineOneBreak, pow_one, hs, spoke_block_prob,
    prod_fin6_split, arm_weak cfg hr hp, arm_screens cfg hq0 hq1, witnessAllMissProd_eq]
  ring

end Percolation.BondChain.Spokes
