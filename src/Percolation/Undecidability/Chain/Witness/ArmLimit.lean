/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.ArmLayer
public import Percolation.Undecidability.Chain.Witness.RowProducts

/-!
# Limits of both screen arms

The weak profile supplies the mass of the permitted side. All terms beyond one
break disappear after division by the appropriate activity scale. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

variable {k : ℕ} {q : ℝ} (cfg : SpokeParams k)

private theorem rate_limit (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (d : Bool) (z : Fin k) (i : Fin 4) :
    Tendsto (fun r => armRate cfg r q (armZone d z) i) (𝓝[>] 0)
      (𝓝 (if d then 1 - cfg.prof i z else cfg.prof i z)) := by
  let η (r : ℝ) := witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) (k * r)
  let b (r : ℝ) := 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) (k * r)
  let x (r : ℝ) := (1 - 2 * η r) * cfg.prof i z + 2 * η r
  have hη : Tendsto η (𝓝[>] 0) (𝓝 0) := witnessShiftD_tendsto_zero
  have hb : Tendsto b (𝓝[>] 0) (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (witnessShiftD_tendsto_zero (k := k) (u := cfg.u ⟨i.val, by omega⟩))
  have hx : Tendsto x (𝓝[>] 0) (𝓝 (cfg.prof i z)) := by
    simpa only [x, mul_zero, sub_zero, one_mul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hη.const_mul 2)).mul_const
        (cfg.prof i z)).add (hη.const_mul 2)
  have hm : Tendsto (fun r => b r * (if d then 1 - x r else x r)) (𝓝[>] 0)
      (𝓝 (if d then 1 - cfg.prof i z else cfg.prof i z)) := by
    cases d
    · simpa only [one_mul, Bool.false_eq_true, ↓reduceIte] using hb.mul hx
    · simpa only [one_mul, ↓reduceIte] using hb.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hx)
  have he : Tendsto (fun r => armRate cfg r q (armZone d z) i -
      b r * (if d then 1 - x r else x r)) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero, zero_pow (by decide : 4 ≠ 0)]
      using ((hid.const_mul (k : ℝ)).pow 4).const_mul 20)
    filter_upwards [bernProb_weak_hit_only_subset_approx hq0 hq1 cfg i (armZone d z)]
      with r h
    have hj : (∑ w ∈ armZone d z, witnessSpokeWeight k (η r) (cfg.prof i) w) =
        if d then 1 - x r else x r := by
      cases d
      · rw [armZone, ite_eq_right Bool.false_ne_true, sum_filter, sum_witnessSpokeWeight_le cfg.hk]
        rfl
      · rw [armZone, ite_eq_left rfl, sum_filter, sum_witnessSpokeWeight_gt cfg.hk]
        rfl
    rw [Real.norm_eq_abs, ← hj]
    exact h
  simpa only [sub_add_cancel, zero_add] using he.add hm

private theorem arm_tail_bound {r : ℝ}
    (hd1 : ∀ i : Fin 4, witnessShiftD (cfg.u ⟨i.val, by omega⟩) (k * r) ≤ 1)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1)
    (d : Bool) (T : Finset (Fin 2)) (j : Option (Fin 4)) (b : Fin k → Bool) :
    bernProb (spokeOnlyBias r q cfg) {s | spokePathPart k b (fun p w => s (p, w)) ∈
      armEvent d T j} ≤ 2 * armWeight j (fun _ => (k * r) ^ 4) := by
  have hb : IsBias (spokeOnlyBias r q cfg) := fun e => ⟨(hp e.1 e.2).1, (hp e.1 e.2).2.le⟩
  cases j with
  | none => exact (bernProb_le_one hb _).trans (by rw [armWeight]; norm_num)
  | some i =>
    have hreq := required_spokes_le hb b (armEvent d T (some i)) {weakProbe i}
      (fun π hπ p hp' => by
        rw [mem_singleton] at hp'
        subst hp'
        intro hs
        have ht : probeIdx (weakProbe i) ≠ tip d := by
          cases d
          · exact probeIdx_ne_anchorA _
          · exact probeIdx_ne_anchorB _
        exact ht (hs _ (π.symm (hπ.2.1 i rfl))).symm)
    refine hreq.trans ?_
    rw [prod_singleton, armWeight]
    simp_rw [spokeOnlyBias_weak_eq]
    rw [← mul_sum, sum_witnessSpokeWeight cfg.hk, mul_one, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [hd1 i]) (by positivity)

private theorem arm_tail (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (d : Bool) (T : Finset (Fin 2)) (j : Option (Fin 4)) :
    Tendsto (fun r =>
      (∑ b ∈ univ.filter (fun b : Fin k → Bool => 2 ≤ numBreaks b),
        bernWeight (fun _ : Fin k => 1 - r) b * bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ armEvent d T j}) /
        (massO (spokePathLaw r q cfg) * armWeight j (fun _ => scaleH (spokePathLaw r q cfg))))
      (𝓝[>] 0) (𝓝 0) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr cfg.hk
  let A := witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1
  obtain ⟨hA, hpos, -, hh, hO, -⟩ := spokePath_scale_tendsto hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ (by
    simpa only [mul_zero] using hid.const_mul ((2 ^ k : ℝ) * 2 / ((A / 2) * (1 / 2) * k)))
  · filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg, hpos] with
      r ⟨hr, _, _, _, hp⟩ ⟨hA', hO'⟩
    have hb : IsBias (spokeOnlyBias r q cfg) := fun e => ⟨(hp e.1 e.2).1, (hp e.1 e.2).2.le⟩
    refine div_nonneg (sum_nonneg fun b _ => mul_nonneg (bernWeight_nonneg
      (fun _ => ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩) b) (bernProb_nonneg hb _))
        (mul_nonneg hO'.le ?_)
    cases j
    · exact zero_le_one
    · exact (scaleH_pos hA' hO').le
  · filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
      hO.eventually (Ioi_mem_nhds (half_lt_self hA)),
      hh.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
      r ⟨hr, hd, _, _, hp⟩ hO' hh'
    let F := armWeight j (fun _ => (k * r) ^ 4)
    have hkr := mul_pos hk hr.1
    have hF : 0 < F := by cases j <;> first | exact zero_lt_one | exact pow_pos hkr _
    have hlo : A / 2 * (k * r) ≤ massO (spokePathLaw r q cfg) := (lt_div_iff₀ hkr).mp hO' |>.le
    have hhi : 1 / 2 * F ≤ armWeight j (fun _ => scaleH (spokePathLaw r q cfg)) := by
      cases j
      · change (1 : ℝ) / 2 * 1 ≤ 1
        norm_num
      · exact (lt_div_iff₀ (pow_pos hkr 4)).mp hh' |>.le
    have ha : 0 < A := hA
    have hf := mul_le_mul hlo hhi (by positivity)
        ((by positivity : 0 < A / 2 * (k * r)).le.trans hlo)
    refine (div_le_div₀ (by positivity) (sum_spine_tail_le hr.1.le hr.2.le 2 _
      (fun b _ => arm_tail_bound cfg hd hp d T j b) (by positivity))
        (mul_pos (mul_pos (half_pos ha) hkr) (mul_pos (by norm_num) hF)) hf).trans_eq ?_
    change 2 ^ k * r ^ 2 * (2 * F) / (A / 2 * (k * r) * (1 / 2 * F)) = _
    field_simp [hr.1.ne']

/-- A single one-break formula for ordinary and primed arms on either side of the spine. -/
theorem arm_limit (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (d : Bool) (T : Finset (Fin 2)) (j : Option (Fin 4)) :
    Tendsto (fun r => lawProb (spokePathLaw r q cfg) (armEvent d T j) /
      (massO (spokePathLaw r q cfg) * armWeight j (fun _ => scaleH (spokePathLaw r q cfg))))
      (𝓝[>] 0) (𝓝 ((∑ z : Fin k,
        armWeight j (fun i => if d then 1 - cfg.prof i z else cfg.prof i z) *
          armFactor cfg q T (armZone d z)) / (k : ℝ))) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr cfg.hk
  obtain ⟨hA, hpos, -, hh, hO, hQ⟩ := spokePath_scale_tendsto hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hfac : Tendsto (fun r => (1 - r) ^ (k - 1) * witnessAllMissProd r q cfg /
      (massO (spokePathLaw r q cfg) / (k * r))) (𝓝[>] 0) (𝓝 1) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hid).pow (k - 1)).mul hQ).div hO hA.ne'
    rw [sub_zero, one_pow, one_mul, div_self hA.ne'] at h
    exact h
  have hs : Tendsto (fun r => armWeight j (fun _ => (k * r) ^ 4) /
      armWeight j (fun _ => scaleH (spokePathLaw r q cfg))) (𝓝[>] 0) (𝓝 1) := by
    cases j
    · simp only [armWeight, div_one]; exact tendsto_const_nhds
    · simpa only [armWeight, inv_div, inv_one] using hh.inv₀ one_ne_zero
  have havg : Tendsto (fun r => (∑ z : Fin k, armWeight j (armRate cfg r q (armZone d z)) *
      armFactor cfg q T (armZone d z)) / (k : ℝ)) (𝓝[>] 0) (𝓝 ((∑ z : Fin k,
      armWeight j (fun i => if d then 1 - cfg.prof i z else cfg.prof i z) *
        armFactor cfg q T (armZone d z)) / (k : ℝ))) := by
    refine (tendsto_finsetSum univ fun z _ => Tendsto.mul_const _ ?_).div_const _
    cases j
    · exact tendsto_const_nhds
    · exact rate_limit cfg hq0 hq1 d z _
  have h := ((hfac.mul hs).mul havg).add (arm_tail cfg hq0 hq1 d T j)
  simp only [one_mul, add_zero] at h
  refine h.congr' ?_
  filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg, hpos]
    with r ⟨hr, _, _, _, hp⟩ ⟨ha, ho⟩
  rw [lawProb_spokePathLaw_eq_sum_spine, sum_univ_split_0_1_2]
  have he : ∑ b ∈ univ.filter (fun b : Fin k → Bool => numBreaks b = 0),
      bernWeight (fun _ : Fin k => 1 - r) b * bernProb (spokeOnlyBias r q cfg)
        {s | spokePathPart k b (fun p w => s (p, w)) ∈ armEvent d T j} = 0 := by
    refine sum_eq_zero fun b hb => ?_
    rw [(spokePath_numBreaks_eq_zero_iff b).mp (mem_filter.mp hb).2]
    have e : {s : Fin 6 × Fin (k + 1) → Bool |
        spokePathPart k (spineAllOpen k) (fun p w => s (p, w)) ∈ armEvent d T j} = ∅ := by
      ext s; simp [arm_all_open]
    rw [e, bernProb_empty, mul_zero]
  rw [he, zero_add, arm_one_layer cfg hq0 hq1 hr.1 hp, add_div]
  congr 1
  have hw : 0 < armWeight j (fun _ => scaleH (spokePathLaw r q cfg)) := by
    cases j <;> first | exact zero_lt_one | exact scaleH_pos ha ho
  field_simp [hr.1.ne']

end Percolation.BondChain.Spokes
