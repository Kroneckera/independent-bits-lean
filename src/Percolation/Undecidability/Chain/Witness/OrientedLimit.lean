/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Witness.OrientedEvent
public import Percolation.Undecidability.Chain.Witness.RowProducts

/-!
# The leading oriented layer

The one-break term factors over probes. The contribution of all later layers is
smaller by one power of the break probability. See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondChain.Spokes

private theorem orientedRow_oneBreak_sum_eq {k : ℕ} {r q : ℝ} (hr0 : 0 < r)
    (cfg : SpokeParams k)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1)
    {L R : Finset (Fin 4)} (hdisj : Disjoint L R) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b = 1),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ orientedEvent L R} =
      (1 - r) ^ (k - 1) * r * witnessAllMissProd r q cfg *
        (((k : ℝ) * r) ^ 4) ^ (L.card + R.card) *
        ∑ z : Fin k,
          (∏ i ∈ L,
            bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
              {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = true) ∧
                ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = false} /
              (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i)) *
          (∏ j ∈ R,
            bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
              {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = true) ∧
                ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = false} /
              (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos (mul_pos hkpos hr0) 4
  rw [sum_spine_numBreaks_eq_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [bernWeight_spine_eq, numBreaks_spineOneBreak, pow_one]
  let P : Fin 6 → (Fin (k + 1) → Bool) → Prop := fun p sp =>
    if h4 : p.val < 4 then
      let i : Fin 4 := ⟨p.val, h4⟩
      if i ∈ L then (∃ w : Fin (k + 1), w.val ≤ z.val ∧ sp w = true) ∧
        ∀ w : Fin (k + 1), z.val < w.val → sp w = false
      else if i ∈ R then (∃ w : Fin (k + 1), z.val < w.val ∧ sp w = true) ∧
        ∀ w : Fin (k + 1), w.val ≤ z.val → sp w = false
      else ∀ w : Fin (k + 1), sp w = false
    else ∀ w : Fin (k + 1), sp w = false
  have hset : {s : Fin 6 × Fin (k + 1) → Bool |
      spokePathPart k (spineOneBreak z) (fun p w => s (p, w)) ∈ orientedEvent L R} =
      {s | ∀ p : Fin 6, P p (fun w => s (p, w))} := by
    ext s; exact spokePath_orientedEvent_oneBreak_iff z (fun p w => s (p, w)) hdisj
  rw [hset, spoke_block_prob, prod_fin6_split]
  have hsc_eq : ∏ sc : Fin 2,
      bernProb (fun w => spokeOnlyBias r q cfg (screenProbe sc, w))
        {sp | P (screenProbe sc) sp} =
      witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1 := by
    rw [Fin.prod_univ_two]
    congr 1
    · have hs : {sp : Fin (k + 1) → Bool | P (screenProbe 0) sp} =
          {sp | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = false} := by
        ext sp
        have h4 : ¬(screenProbe (0 : Fin 2)).val < 4 := by decide
        simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_imp_iff, P, h4, ↓reduceDIte]
      rw [hs, bernProb_forall_mem_false, witnessScreenMissProd]
      exact Finset.prod_congr rfl fun w _ => spokeOnlyBias_screen_eq r q cfg 0 w
    · have hs : {sp : Fin (k + 1) → Bool | P (screenProbe 1) sp} =
          {sp | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = false} := by
        ext sp
        have h4 : ¬(screenProbe (1 : Fin 2)).val < 4 := by decide
        simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_imp_iff, P, h4, ↓reduceDIte]
      rw [hs, bernProb_forall_mem_false, witnessScreenMissProd]
      exact Finset.prod_congr rfl fun w _ => spokeOnlyBias_screen_eq r q cfg 1 w
  rw [hsc_eq, witnessAllMissProd_eq]
  have hweak_fac : ∀ i : Fin 4,
      bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
        {sp | P (weakProbe i) sp} =
      witnessWeakMissProd r q cfg i *
        (if i ∈ L then (((k : ℝ) * r) ^ 4) *
            (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
              {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = true) ∧
                ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = false} /
              (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i))
          else if i ∈ R then (((k : ℝ) * r) ^ 4) *
            (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
              {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = true) ∧
                ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = false} /
              (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i))
          else 1) := fun i => by
    have hQw_pos : 0 < witnessWeakMissProd r q cfg i :=
      Finset.prod_pos fun w _ => sub_pos.2 (hp (weakProbe i) w).2
    have hlt4 : (weakProbe i).val < 4 := i.isLt
    have hi_eq : (⟨(weakProbe i).val, hlt4⟩ : Fin 4) = i := Fin.ext rfl
    by_cases hiL : i ∈ L
    · simp only [hiL, ↓reduceIte]
      have hset_i : {sp : Fin (k + 1) → Bool | P (weakProbe i) sp} =
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = false} := by
        ext sp
        simp only [Set.mem_ofPred_eq, P, hlt4, ↓reduceDIte, hi_eq, hiL, ↓reduceIte,
          Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      rw [hset_i]; field_simp [hh0_pos.ne', hQw_pos.ne']
    · by_cases hiR : i ∈ R
      · simp only [hiL, hiR, ↓reduceIte]
        have hset_i : {sp : Fin (k + 1) → Bool | P (weakProbe i) sp} =
            {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = true) ∧
              ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = false} := by
          ext sp
          simp only [Set.mem_ofPred_eq, P, hlt4, ↓reduceDIte, hi_eq, hiL, hiR, ↓reduceIte,
            Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        rw [hset_i]; field_simp [hh0_pos.ne', hQw_pos.ne']
      · simp only [hiL, hiR, ↓reduceIte, mul_one]
        have hset_i : {sp : Fin (k + 1) → Bool | P (weakProbe i) sp} =
            {sp | ∀ w ∈ (Finset.univ : Finset (Fin (k + 1))), sp w = false} := by
          ext sp
          simp only [Set.mem_ofPred_eq, P, hlt4, ↓reduceDIte, hi_eq, hiL, hiR, ↓reduceIte,
            Finset.mem_univ, true_imp_iff]
        rw [hset_i, bernProb_forall_mem_false, witnessWeakMissProd]
  simp_rw [hweak_fac]
  rw [Finset.prod_mul_distrib]
  let f : Fin 4 → ℝ := fun i =>
    if i ∈ L then (((k : ℝ) * r) ^ 4) *
        (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i))
      else if i ∈ R then (((k : ℝ) * r) ^ 4) *
        (bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i))
      else 1
  have hsplitLR : ∏ i : Fin 4, f i =
      ((((k : ℝ) * r) ^ 4) ^ (L.card + R.card)) *
      ((∏ i ∈ L,
          bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
            {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = true) ∧
              ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = false} /
            (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i)) *
       (∏ j ∈ R,
          bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
            {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = true) ∧
              ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = false} /
            (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j))) := by
    rw [← Finset.prod_mul_prod_compl (L ∪ R)]
    have hcomp1 : ∏ i ∈ (L ∪ R)ᶜ, f i = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hni : i ∉ L ∪ R := Finset.mem_compl.1 hi
        rw [Finset.mem_union, not_or] at hni
        simp [f, hni.1, hni.2]
    rw [hcomp1, mul_one, Finset.prod_union hdisj]
    have hL_eq : ∏ i ∈ L, f i =
        (((k : ℝ) * r) ^ 4) ^ L.card * ∏ i ∈ L,
          bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
            {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = true) ∧
              ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = false} /
            (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi => by simp [f, hi]
    have hR_eq : ∏ j ∈ R, f j =
        (((k : ℝ) * r) ^ 4) ^ R.card * ∏ j ∈ R,
          bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
            {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = true) ∧
              ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = false} /
            (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j hj => by
        have hnj : j ∉ L := Finset.disjoint_right.1 hdisj hj
        simp [f, hnj, hj]
    rw [hL_eq, hR_eq, pow_add]; ring
  change (1 - r) ^ (k - 1) * r *
      (((∏ x : Fin 4, witnessWeakMissProd r q cfg x) * ∏ i : Fin 4, f i) *
      (witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1)) = _
  rw [hsplitLR]; ring

private theorem orientedRow_tail2_le {k : ℕ} {r q : ℝ}
    (cfg : SpokeParams k)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd1 : ∀ i : Fin 4, witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 1)
    (hp : ∀ p w, spokeOnlyBias r q cfg (p, w) ∈ Set.Ico (0 : ℝ) 1)
    {L R : Finset (Fin 4)} (hdisj : Disjoint L R) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 2 ≤ numBreaks b),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ orientedEvent L R} ≤
      (2 ^ k : ℝ) * r ^ 2 * (2 * ((k : ℝ) * r) ^ 4) ^ (L.card + R.card) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos (mul_pos hkpos hr.1) 4
  have hbias : IsBias (spokeOnlyBias r q cfg) :=
    fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
  refine sum_spine_tail_le hr.1.le hr.2.le 2 _ (fun b _ => ?_) (by positivity)
  have hreq := required_spokes_le hbias b (orientedEvent L R) ((L ∪ R).image weakProbe)
    (fun π hπ p hp' => by
      rw [Finset.mem_image] at hp'
      rcases hp' with ⟨i, hi, rfl⟩
      rw [Finset.mem_union] at hi
      rcases hi with hiL | hiR
      · intro hsing
        have hrel : π (weakIdx i) anchorA :=
          π.symm (hπ.2.1.1 anchorA (by simp) (weakIdx i)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiL)))
        exact probeIdx_ne_anchorA (weakProbe i) (hsing anchorA hrel).symm
      · intro hsing
        have hrel : π (weakIdx i) anchorB :=
          π.symm (hπ.2.2.1.1 anchorB (by simp) (weakIdx i)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hiR)))
        exact probeIdx_ne_anchorB (weakProbe i) (hsing anchorB hrel).symm)
  refine hreq.trans ?_
  have hcard : ((L ∪ R).image weakProbe).card = L.card + R.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
      have := congrArg Fin.val h; simp only [weakProbe] at this; exact this)),
      Finset.card_union_of_disjoint hdisj]
  calc ∏ p ∈ (L ∪ R).image weakProbe, ∑ w : Fin (k + 1), spokeOnlyBias r q cfg (p, w)
      ≤ ∏ _p ∈ (L ∪ R).image weakProbe, (2 * ((k : ℝ) * r) ^ 4) := by
        gcongr with p hp'
        · intro p _; exact Finset.sum_nonneg fun w _ => (hp p w).1
        · rw [Finset.mem_image] at hp'
          rcases hp' with ⟨i, _, rfl⟩
          simp_rw [spokeOnlyBias_weak_eq]
          rw [← Finset.mul_sum, sum_witnessSpokeWeight cfg.hk, mul_one]
          have hbi : 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 2 := by
            linarith only [hd1 i]
          exact (mul_le_mul_of_nonneg_left hbi hh0_pos.le).trans_eq (by ring)
    _ = (2 * ((k : ℝ) * r) ^ 4) ^ (L.card + R.card) := by rw [Finset.prod_const, hcard]

private theorem orientedRow_Qall_ge_eventually {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) :
    let A0 := witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1
    ∀ᶠ r in 𝓝[>] (0 : ℝ), A0 / 2 ≤ witnessAllMissProd r q cfg := by
  intro A0
  have hA0 : 0 < A0 :=
    mul_pos (witnessScreenMissProd_pos hq0 (by linarith only [hq1]) cfg.hv 0)
      (witnessScreenMissProd_pos hq0 (by linarith only [hq1]) cfg.hv 1)
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun r : ℝ => 4 * ((k : ℝ) * r) ^ 4) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by norm_num : 4 ≠ 0)] using
      ((hid.const_mul (k : ℝ)).pow 4).const_mul 4
  filter_upwards [Filter.eventually_all.2 fun i =>
      witnessWeakMissProd_approx hq0 hq1 cfg i,
    ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with r hall h16
  rw [witnessAllMissProd_eq]
  have hge (i : Fin 4) : (15 / 16 : ℝ) ≤ witnessWeakMissProd r q cfg i := by
    have := (abs_le.1 ((hall i).2.trans h16)).1; linarith only [this]
  have hprod : (1 / 2 : ℝ) ≤ ∏ i : Fin 4, witnessWeakMissProd r q cfg i := by
    have hge4 : (15 / 16 : ℝ) ^ 4 ≤ ∏ i : Fin 4, witnessWeakMissProd r q cfg i := by
      calc (15 / 16 : ℝ) ^ 4 = ∏ _i : Fin 4, (15 / 16 : ℝ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin 4, witnessWeakMissProd r q cfg i := by
            gcongr with i _
            exact hge i
    linarith only [hge4, show (1 / 2 : ℝ) ≤ (15 / 16 : ℝ) ^ 4 by norm_num]
  have hA0_eq : witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1 = A0 := rfl
  rw [hA0_eq]
  calc A0 / 2 = (1 / 2 : ℝ) * A0 := by ring
    _ ≤ (∏ i : Fin 4, witnessWeakMissProd r q cfg i) * A0 :=
        mul_le_mul_of_nonneg_right hprod hA0.le

private theorem orientedRow_lr_ev {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (i : Fin 4) (z : Fin k),
      |bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i) -
        (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
          witnessShiftProf r cfg i z| ≤ 20 * ((k : ℝ) * r) ^ 4) ∧
    (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (i : Fin 4) (z : Fin k),
      |bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
          {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = true) ∧
            ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = false} /
          (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i) -
        (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
          (1 - witnessShiftProf r cfg i z)| ≤ 20 * ((k : ℝ) * r) ^ 4) := by
  refine ⟨Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun z => ?_,
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun z => ?_⟩
  · filter_upwards [bernProb_weak_hit_only_subset_approx hq0 hq1 cfg i
        (Finset.univ.filter fun w : Fin (k + 1) => w.val ≤ z.val)] with r hr'
    rw [Finset.sum_filter, sum_witnessSpokeWeight_le cfg.hk] at hr'
    exact hr'
  · filter_upwards [bernProb_weak_hit_only_subset_approx hq0 hq1 cfg i
        (Finset.univ.filter fun w : Fin (k + 1) => z.val < w.val)] with r hr'
    rw [Finset.sum_filter, sum_witnessSpokeWeight_gt cfg.hk] at hr'
    exact hr'

/-- Oriented rows are shifted profile moments up to linear error in the break rate. -/
theorem orientedRow_spokePathLaw_approx {k : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (cfg : SpokeParams k)
    {L R : Finset (Fin 4)} (hdisj : Disjoint L R) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |orientedRow (spokePathLaw r q cfg) L R -
        (∑ z : Fin k,
          (∏ i ∈ L, (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
            witnessShiftProf r cfg i z) *
          (∏ j ∈ R, (1 + witnessShiftD (cfg.u ⟨j.val, by omega⟩) ((k : ℝ) * r)) *
            (1 - witnessShiftProf r cfg j z))) / (k : ℝ)| ≤ C * r := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 cfg.hk
  let A0 := witnessScreenMissProd k q cfg.v 0 * witnessScreenMissProd k q cfg.v 1
  obtain ⟨hA0, hpos, _, C_rho, hrho⟩ :=
    ratioRho_and_scaleH_spokePathLaw_approx hq0 hq1 cfg
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  obtain ⟨hL_ev, hR_ev⟩ :=
    orientedRow_lr_ev hq0 hq1 cfg
  let d := L.card + R.card
  have hd_le4 : d ≤ 4 := by
    have := Finset.card_union_of_disjoint hdisj
    have hle : (L ∪ R).card ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
    simp only [Fintype.card_fin] at hle; omega
  have hQall_ge :=
    orientedRow_Qall_ge_eventually hq0 hq1 cfg
  have hr_small : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r ≤ 1 / 2 ∧ |C_rho| * r ≤ 1 / 4 ∧ 20 * ((k : ℝ) * r) ^ 4 ≤ 1 ∧ ((k : ℝ) * r) ^ 4 ≤ r := by
    have ht1 : Tendsto (fun r : ℝ => |C_rho| * r) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hid.const_mul |C_rho|
    have ht2 : Tendsto (fun r : ℝ => 20 * ((k : ℝ) * r) ^ 4) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, zero_pow (by norm_num : 4 ≠ 0)] using
        ((hid.const_mul (k : ℝ)).pow 4).const_mul 20
    have ht3 : Tendsto (fun r : ℝ => (k : ℝ) ^ 4 * r ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_pow (by norm_num : 3 ≠ 0), mul_zero] using
        (hid.pow 3).const_mul ((k : ℝ) ^ 4)
    filter_upwards [self_mem_nhdsWithin,
      hid.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      ht1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      ht2.eventually (Iic_mem_nhds zero_lt_one),
      ht3.eventually (Iic_mem_nhds zero_lt_one)] with r hr0 h1 h2 h3 h4
    have hr0' : 0 < r := hr0
    exact ⟨h1, h2, h3, by
      have : ((k : ℝ) * r) ^ 4 = ((k : ℝ) ^ 4 * r ^ 3) * r := by ring
      rw [this]; exact mul_le_of_le_one_left hr0'.le h4⟩
  let C_tail : ℝ :=
    (2 ^ k : ℝ) * 2 ^ d / (((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) * (A0 / 2)) * (3 / 4 : ℝ) ^ d)
  let C_O : ℝ := (2 ^ k : ℝ) / ((k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) * (A0 / 2))
  let C_h : ℝ := (d : ℝ) * 2 ^ d * 4 * |C_rho|
  refine ⟨C_tail + 16 * (C_O + 1) * 16 + 16 * C_h + 16 * (4 * 3 ^ 4 * 20), ?_⟩
  filter_upwards [spokeOnlyBias_mem_Ico_eventually hq0 hq1 cfg,
    hpos, hrho, hL_ev, hR_ev, hQall_ge, hr_small]
    with r ⟨hr, hd1, hd2, _, hp⟩ ⟨hA_pos, hO_pos⟩ ⟨_, hh_ap⟩ hL_ap hR_ap hQ_ge ⟨hr2, hCr, h20, hk4⟩
  have hbias : IsBias (spokeOnlyBias r q cfg) :=
    fun pw => ⟨(hp pw.1 pw.2).1, (hp pw.1 pw.2).2.le⟩
  have hkr_pos : 0 < (k : ℝ) * r := mul_pos hkpos hr.1
  have hh0_pos : 0 < ((k : ℝ) * r) ^ 4 := pow_pos hkr_pos 4
  have hh_pos : 0 < scaleH (spokePathLaw r q cfg) := scaleH_pos hA_pos hO_pos
  rw [orientedRow, lawProb_spokePathLaw_eq_sum_spine, sum_univ_split_0_1_2]
  have h0 : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => numBreaks b = 0),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ orientedEvent L R} = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    have hba := (spokePath_numBreaks_eq_zero_iff b).1 (Finset.mem_filter.1 hb).2
    subst hba
    have hempty : {s : Fin 6 × Fin (k + 1) → Bool |
        spokePathPart k (spineAllOpen k) (fun p w => s (p, w)) ∈ orientedEvent L R} = ∅ := by
      ext s; simp [spokePath_not_orientedEvent_of_allOpen]
    rw [hempty, bernProb_empty, mul_zero]
  rw [h0, zero_add, orientedRow_oneBreak_sum_eq hr.1 cfg hp hdisj]
  have hTail_nn : 0 ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 2 ≤ numBreaks b),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ orientedEvent L R} :=
    Finset.sum_nonneg fun b _ => mul_nonneg
      (bernWeight_nonneg (fun _ => ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1.le⟩) b)
      (bernProb_nonneg hbias _)
  have hTail_le : ∑ b ∈ Finset.univ.filter (fun b : Fin k → Bool => 2 ≤ numBreaks b),
      bernWeight (fun _ : Fin k => 1 - r) b *
        bernProb (spokeOnlyBias r q cfg)
          {s | spokePathPart k b (fun p w => s (p, w)) ∈ orientedEvent L R} ≤
      (2 ^ k : ℝ) * r ^ 2 * (2 * ((k : ℝ) * r) ^ 4) ^ d :=
    orientedRow_tail2_le cfg hr hd1 hp hdisj
  obtain ⟨hO_lo, hO_hi⟩ := massO_spokePathLaw_bounds hr cfg hp
  have hxt_icc (i : Fin 4) (z : Fin k) : witnessShiftProf r cfg i z ∈ Set.Icc (0 : ℝ) 1 := by
    unfold witnessShiftProf
    have hη0 := witnessShiftD_nonneg (u := cfg.u ⟨i.val + 4, by omega⟩) hkr_pos.le
    have hη1 := hd2 i
    have hp0 := (cfg.range i z).1; have hp1 := (cfg.range i z).2
    have h1 : 0 ≤ (1 - 2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r))
        * cfg.prof i z :=
      mul_nonneg (by linarith only [hη1]) hp0
    have h2 : (1 - 2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r)) * cfg.prof i z ≤
        1 - 2 * witnessShiftD (cfg.u ⟨i.val + 4, by omega⟩) ((k : ℝ) * r) :=
      mul_le_of_le_one_right (by linarith only [hη1]) hp1
    exact ⟨by linarith only [hη0, h1], by linarith only [h2]⟩
  obtain ⟨hStgt_le, hSdiff⟩ := orientedRow_sum_bounds hkpos h20 hk4 hh0_pos.le hdisj
    (aL := fun i z => bernProb (fun w => spokeOnlyBias r q cfg (weakProbe i, w))
      {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = true) ∧
        ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => w.val ≤ z.val), sp w = false} /
      (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg i))
    (aR := fun j z => bernProb (fun w => spokeOnlyBias r q cfg (weakProbe j, w))
      {sp | (∃ w ∈ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = true) ∧
        ∀ w ∉ Finset.univ.filter (fun w : Fin (k + 1) => z.val < w.val), sp w = false} /
      (((k : ℝ) * r) ^ 4 * witnessWeakMissProd r q cfg j))
    (bL := fun i z => (1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r)) *
      witnessShiftProf r cfg i z)
    (bR := fun j z => (1 + witnessShiftD (cfg.u ⟨j.val, by omega⟩) ((k : ℝ) * r)) *
      (1 - witnessShiftProf r cfg j z))
    (fun i z => by
      have hbi0 : 0 ≤ 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) := by
        linarith only [witnessShiftD_nonneg (u := cfg.u ⟨i.val, by omega⟩) hkr_pos.le]
      have hbi2 : 1 + witnessShiftD (cfg.u ⟨i.val, by omega⟩) ((k : ℝ) * r) ≤ 2 := by
        linarith only [hd1 i]
      rw [abs_mul, abs_of_nonneg hbi0, abs_of_nonneg (hxt_icc i z).1]
      exact (mul_le_mul hbi2 (hxt_icc i z).2 (hxt_icc i z).1 zero_le_two).trans_eq (mul_one _))
    (fun j z => by
      have hbj0 : 0 ≤ 1 + witnessShiftD (cfg.u ⟨j.val, by omega⟩) ((k : ℝ) * r) := by
        linarith only [witnessShiftD_nonneg (u := cfg.u ⟨j.val, by omega⟩) hkr_pos.le]
      have hbj2 : 1 + witnessShiftD (cfg.u ⟨j.val, by omega⟩) ((k : ℝ) * r) ≤ 2 := by
        linarith only [hd1 j]
      rw [abs_mul, abs_of_nonneg hbj0, abs_of_nonneg (sub_nonneg.2 (hxt_icc j z).2)]
      exact (mul_le_mul hbj2 (by linarith only [(hxt_icc j z).1])
        (sub_nonneg.2 (hxt_icc j z).2) zero_le_two).trans_eq (mul_one _))
    hL_ap hR_ap
  exact orientedRow_scale_combine hkpos hr.1 hr2 hA0 hO_pos hh_pos hh0_pos hQ_ge hTail_nn
    hd_le4 hCr hO_lo hO_hi hTail_le hh_ap hStgt_le hSdiff

end Percolation.BondChain.Spokes
