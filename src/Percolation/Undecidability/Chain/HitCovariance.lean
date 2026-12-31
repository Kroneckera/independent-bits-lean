/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.FreePairCost
public import Percolation.ThreePoint.Entropy.Basic

/-!
# Hit covariances and the wired three-point network

Keep stages supported on a given probe pair and wire their ends to one vertex. The
three-point defect then requires a free pair. A product estimate transfers the wired
covariance bound to the sum of local covariances.

See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain

/-- Harris's inequality gives nonnegative local hit covariances. -/
theorem hitCov_nonneg (C : SerialChain (Fin 6)) (z : Fin C.len) (i j : Fin 6) :
    0 ≤ (C.stages z).hitCov i j :=
  bernCov_nonneg (C.stages z).isBias
    ((C.stages z).isUpperSet_hitsEnd i).monotone_indicator_one
    ((C.stages z).isUpperSet_hitsEnd j).monotone_indicator_one

/-- Complementing the first of two indicators reverses the covariance. -/
theorem cov_compl_left {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (A B : Set (ι → Bool)) :
    bernCov p (Aᶜ.indicator 1) (B.indicator 1) = -bernCov p (A.indicator 1) (B.indicator 1) := by
  have h : Aᶜ.indicator (1 : (ι → Bool) → ℝ) = fun x => -A.indicator 1 x + 1 := by
    funext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [h, bernCov_add_const_left, bernCov_neg_left]

/-- The covariance of misses equals the covariance of hits. -/
theorem cov_compl_both {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (A B : Set (ι → Bool)) :
    bernCov p (Aᶜ.indicator 1) (Bᶜ.indicator 1) = bernCov p (A.indicator 1) (B.indicator 1) := by
  rw [cov_compl_left, bernCov_comm, cov_compl_left, neg_neg, bernCov_comm]

private theorem cov_zero_of_isolated (S : SerialStage (Fin 6)) (i j : Fin 6)
    (h : ∀ e, Sum.inr (Sum.inl i) ∉ S.net.members e) : S.hitCov i j = 0 := by
  have he : {ω | S.hitsEnd i ω} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hh => ?_
    rcases hh with hl | hr
    · exact Sum.inl_ne_inr (isolated_of_no_incident_edges S.net ω h hl)
    · exact Sum.inl_ne_inr (isolated_of_no_incident_edges S.net ω h hr)
  rw [SerialStage.hitCov, he, Set.indicator_empty]; exact bernCov_const_left S.bias 0 _

private theorem cov_zero_off_pair (C : SerialChain (Fin 6)) (z : Fin C.len) {i j : Fin 6}
    (hij : i ≠ j) (h : ¬PairSupport (C.stages z) i j) : (C.stages z).hitCov i j = 0 := by
  rcases C.stage_kind z with hp | ⟨a, b, _, hs⟩
  · exact SerialStage.IsParallel.hitCov_eq_zero _ hp hij
  by_cases hi : i = a ∨ i = b
  · by_cases hj : j = a ∨ j = b
    · change PairSupport (C.stages z) a b at hs
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hij rfl).elim
      · exact (h hs).elim
      · exact (h hs.symm).elim
      · exact (hij rfl).elim
    push Not at hj
    rw [SerialStage.hitCov, bernCov_comm]
    exact cov_zero_of_isolated _ _ _ (hs j hj.1 hj.2)
  push Not at hi
  exact cov_zero_of_isolated _ _ _ (hs i hi.1 hi.2)

variable (C : SerialChain (Fin 6)) (B : Finset (Fin C.len))

private def someHit (i : Fin 6) : Set (C.Edge → Bool) :=
  {ω | ∃ z ∈ B, (C.stages z).hitsEnd i (fun e => ω ⟨z, e⟩)}

private theorem prob_not_someHit (i : Fin 6) :
    bernProb C.toBias (someHit C B i)ᶜ = ∏ z ∈ B, (C.stages z).missProb i := by
  rw [← prob_no_hits]; congr 1; ext; simp [someHit]

private theorem prob_joint_miss (i j : Fin 6) :
    bernProb C.toBias ((someHit C B i)ᶜ ∩ (someHit C B j)ᶜ) =
      ∏ z ∈ B, ((C.stages z).missProb i * (C.stages z).missProb j + (C.stages z).hitCov i j) := by
  have he : (someHit C B i)ᶜ ∩ (someHit C B j)ᶜ = {ω | ∀ z ∈ B,
      ¬(C.stages z).hitsEnd i (fun e => ω ⟨z, e⟩) ∧
        ¬(C.stages z).hitsEnd j (fun e => ω ⟨z, e⟩)} := by
    ext; simp [someHit, forall_and]
  rw [he, C.bernProb_forall_stage_subset B (fun z ω =>
    ¬(C.stages z).hitsEnd i ω ∧ ¬(C.stages z).hitsEnd j ω)]
  refine prod_congr rfl fun z _ => ?_
  rw [SerialStage.hitCov, ← cov_compl_both, bernCov_indicator_one, bernProb_compl, bernProb_compl,
    SerialStage.missProb, SerialStage.missProb, SerialStage.hitProb, SerialStage.hitProb,
    add_sub_cancel]
  rfl

private theorem sum_hitCov_le_bernCov_hits {μ : Setoid (Fin 8) → ℝ} (hC : chainLawEight C = μ)
    (hA : 0 < massA μ) (i j : Fin 6) :
    massA μ ^ 2 * ∑ z ∈ B, (C.stages z).hitCov i j ≤
      bernCov C.toBias ((someHit C B i).indicator 1) ((someHit C B j).indicator 1) := by
  rw [← cov_compl_both, bernCov_indicator_one, prob_joint_miss, prob_not_someHit, prob_not_someHit,
    ← prod_mul_distrib]
  let q (z : Fin C.len) := (C.stages z).missProb i * (C.stages z).missProb j
  let d (z : Fin C.len) := (C.stages z).hitCov i j
  have hq (z) : 0 ≤ q z := mul_nonneg (C.missProb_pos z i).le (C.missProb_pos z j).le
  have hd (z) : 0 ≤ d z := hitCov_nonneg C z i j
  have hle (k) : massA μ ≤ ∏ z ∈ B, (C.stages z).missProb k := by
    rw [← prob_no_hits, massA_eq_bernProb hC]
    exact bernProb_mono C.isBias_toBias fun _ h z _ => (intactNoHits_of_anchor h z).2 k
  have hqA : massA μ ^ 2 ≤ ∏ z ∈ B, q z := by
    rw [sq, show (∏ z ∈ B, q z) = _ from prod_mul_distrib]
    exact mul_le_mul (hle i) (hle j) hA.le (hA.le.trans (hle i))
  have hp := one_add_sum_le_prod B d fun z _ => hd z
  have hp' : (∏ z ∈ B, q z) * (1 + ∑ z ∈ B, d z) ≤ ∏ z ∈ B, (q z + d z) := by
    refine (mul_le_mul_of_nonneg_left hp (prod_nonneg fun z _ => hq z)).trans ?_
    rw [← prod_mul_distrib]
    refine prod_le_prod₀ (fun z _ => mul_nonneg (hq z) (add_nonneg zero_le_one (hd z)))
      fun z _ => ?_
    have hm (k) : (C.stages z).missProb k ≤ 1 :=
      sub_le_self _ (bernProb_nonneg (C.stages z).isBias _)
    have hq1 : q z ≤ 1 := (mul_le_of_le_one_left (C.missProb_pos z j).le (hm i)).trans (hm j)
    rw [mul_add, mul_one]; exact add_le_add le_rfl (mul_le_of_le_one_left (hd z) hq1)
  refine (mul_le_mul_of_nonneg_right hqA (sum_nonneg fun z _ => hd z)).trans ?_
  rw [le_sub_iff_add_le, add_comm]
  rw [mul_add, mul_one] at hp'
  exact hp'

/-! ### Wiring all stage ends to a common vertex -/

private abbrev WireVert := Unit ⊕ Fin 6 ⊕ Σ z : Fin C.len, Fin (C.stages z).numHidden

private def wire (z : Fin C.len) : Bool ⊕ Fin 6 ⊕ Fin (C.stages z).numHidden → WireVert C
  | .inl _ => .inl ()
  | .inr (.inl k) => .inr (.inl k)
  | .inr (.inr v) => .inr (.inr ⟨z, v⟩)

private def wiredNet : Network (WireVert C) C.Edge where
  members e := if e.1 ∈ B then ((C.stages e.1).net.members e.2).image (wire C e.1) else ∅

private theorem wired_bond : (wiredNet C B).IsBond := by
  rintro ⟨z, e⟩; simp only [wiredNet]; split
  · exact card_image_le.trans ((C.stages z).isBond e)
  · simp

private theorem hit_wired (i : Fin 6) : someHit C B i ⊆
    {ω | (wiredNet C B).conn ω (.inl ()) (.inr (.inl i))} := by
  rintro ω ⟨z, hz, hi⟩
  have hw {u v} (h : (C.stages z).net.conn (fun e => ω ⟨z, e⟩) u v) :
      (wiredNet C B).conn ω (wire C z u) (wire C z v) := by
    rw [Network.conn_iff_reflTransGen] at h ⊢
    induction h with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨e, he, ha, hb⟩ := step
      refine ih.tail ⟨⟨z, e⟩, he, ?_, ?_⟩
      · simpa only [wiredNet, hz, ↓reduceIte] using mem_image_of_mem (wire C z) ha
      · simpa only [wiredNet, hz, ↓reduceIte] using mem_image_of_mem (wire C z) hb
  apply ((wiredNet C B).conn ω).symm'
  exact hi.elim (fun hl => hw hl) (fun hr => hw hr)

private def somePair (i j : Fin 6) : Set (C.Edge → Bool) :=
  {ω | ∃ z : Fin C.len, (C.stages z).isFreePair i j (fun e => ω ⟨z, e⟩)}

private theorem wired_isolated {i j : Fin 6} (hB : ∀ z ∈ B, PairSupport (C.stages z) i j)
    {ω : C.Edge → Bool} (hm : ω ∉ someHit C B i) (hf : ω ∉ somePair C i j) :
    ¬(wiredNet C B).conn ω (.inr (.inl i)) (.inl ()) ∧
    ∀ k, (wiredNet C B).conn ω (.inr (.inl i)) (.inr (.inl k)) → k = i := by
  let W : Set (WireVert C) := {u | match u with
    | .inl _ => False
    | .inr (.inl k) => k = i
    | .inr (.inr ⟨z, v⟩) => (C.stages z).net.conn (fun e => ω ⟨z, e⟩)
      (.inr (.inl i)) (.inr (.inr v))}
  have hw : ∀ e, ω e = true → ∀ a ∈ (wiredNet C B).members e, a ∈ W →
      ∀ b ∈ (wiredNet C B).members e, b ∈ W := by
    rintro ⟨z, e⟩ he a ha haW b hb
    by_cases hz : z ∈ B
    · simp only [wiredNet, hz, ↓reduceIte] at ha hb
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
      have hcu : (C.stages z).net.conn (fun e => ω ⟨z, e⟩) (.inr (.inl i)) u := by
        rcases u with (s | k | t)
        · exact haW.elim
        · rw [show k = i from haW]
        · exact haW
      have hcv := ((C.stages z).net.conn _).trans' hcu (Network.conn_of_mem_members he hu hv)
      have hi : ¬(C.stages z).hitsEnd i (fun e => ω ⟨z, e⟩) := fun h => hm ⟨z, hz, h⟩
      rcases v with (s | k | t)
      · cases s
        · exact (hi (.inl hcv)).elim
        · exact (hi (.inr hcv)).elim
      · change k = i
        by_contra hki
        have hkj : k = j := Classical.byContradiction fun h => hB z hz k hki h e hv
        subst k
        exact hf ⟨z, Ne.symm hki, hcv, hi, misses_of_conn hi hcv⟩
      · exact hcv
    · simp [wiredNet, hz] at ha
  have hW : (.inr (.inl i) : WireVert C) ∈ W := rfl
  exact ⟨fun h => Network.mem_of_conn hw h hW, fun _ h => Network.mem_of_conn hw h hW⟩

private theorem prob_wired_sub (i j : Fin 6) (hB : ∀ z ∈ B, PairSupport (C.stages z) i j) :
    bernProb C.toBias {ω | (wiredNet C B).conn ω (.inl ()) (.inr (.inl i))} -
      bernProb C.toBias (someHit C B i) ≤ ∑ z, (C.stages z).freePairProb i j := by
  have hsub : {ω | (wiredNet C B).conn ω (.inl ()) (.inr (.inl i))} ⊆
      someHit C B i ∪ somePair C i j := by
    intro ω hc
    exact or_iff_not_imp_left.mpr fun hm => Classical.byContradiction fun hf =>
      (wired_isolated C B hB hm hf).1 (((wiredNet C B).conn ω).symm' hc)
  rw [sub_le_iff_le_add']
  exact (bernProb_mono C.isBias_toBias hsub).trans ((bernProb_union_le C.isBias_toBias _ _).trans
    (add_le_add le_rfl (prob_some_freePair_le C i j)))

/-- The wired entropy estimate, retaining the actual three-point defect `δ`. It is at most
the total free-pair cost, independently of the length of the chain. -/
theorem sum_hitCov_le_wired_entropy {C : SerialChain (Fin 6)} {μ : Setoid (Fin 8) → ℝ}
    (hC : chainLawEight C = μ) (hA : 0 < massA μ) {i j : Fin 6} (hij : i ≠ j) :
    let L := ∑ z, (C.stages z).freePairProb i j
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ L ∧ massA μ ^ 2 * ∑ z, (C.stages z).hitCov i j ≤
      4 * Real.negMulLog δ + 2 * L := by
  classical
  intro L
  let B := univ.filter fun z => PairSupport (C.stages z) i j
  have hB : ∀ z ∈ B, PairSupport (C.stages z) i j := fun _ hz => (mem_filter.mp hz).2
  let G := wiredNet C B
  let E (k : Fin 6) := {ω | G.conn ω (.inl ()) (.inr (.inl k))}
  let H := someHit C B
  let D := {ω | G.conn ω (.inr (.inl i)) (.inr (.inl j)) ∧ ω ∉ E i}
  have hd : D ⊆ somePair C i j := by
    rintro ω ⟨hc, hn⟩
    by_contra hf
    exact hij.symm ((wired_isolated C B hB (fun h => hn (hit_wired C B i h)) hf).2 j hc)
  refine ⟨bernProb C.toBias D, bernProb_nonneg C.isBias_toBias _,
    (bernProb_mono C.isBias_toBias hd).trans (prob_some_freePair_le C i j), ?_⟩
  have hsum : ∑ z, (C.stages z).hitCov i j = ∑ z ∈ B, (C.stages z).hitCov i j := by
    symm; refine sum_subset (subset_univ _) fun z _ hz => cov_zero_off_pair C z hij ?_
    exact fun h => hz (mem_filter.mpr ⟨mem_univ _, h⟩)
  rw [hsum]
  refine (sum_hitCov_le_bernCov_hits C B hC hA i j).trans ?_
  have hL : 0 ≤ L := sum_nonneg fun z _ => bernProb_nonneg (C.stages z).isBias _
  let P := bernProb C.toBias
  have hi : P (E i) - P (H i) ≤ L := prob_wired_sub C B i j hB
  have hj : P (E j) - P (H j) ≤ L := by
    refine (prob_wired_sub C B j i (fun z hz => (hB z hz).symm)).trans_eq ?_
    exact sum_congr rfl fun z _ => congrArg (bernProb (C.stages z).bias)
      (Set.ext fun _ => ⟨freePair_symm, freePair_symm⟩)
  have h₁ := (mul_le_mul_of_nonneg_right hi (bernProb_nonneg C.isBias_toBias (E j))).trans
    (mul_le_of_le_one_right hL (bernProb_le_one C.isBias_toBias _))
  have h₂ := (mul_le_mul_of_nonneg_left hj (bernProb_nonneg C.isBias_toBias (H i))).trans
    (mul_le_of_le_one_left hL (bernProb_le_one C.isBias_toBias _))
  have hcap : P (H i ∩ H j) ≤ P (E i ∩ E j) := bernProb_mono C.isBias_toBias
    (Set.inter_subset_inter (hit_wired C B i) (hit_wired C B j))
  have hent := G.bernCov_conn_le_four_negMulLog C.isBias_toBias (wired_bond C B)
    (.inl ()) (.inr (.inl i)) (.inr (.inl j))
  rw [bernCov_indicator_one] at hent ⊢
  change P (E i ∩ E j) - P (E i) * P (E j) ≤ 4 * Real.negMulLog (P D) at hent
  change P (H i ∩ H j) - P (H i) * P (H j) ≤ 4 * Real.negMulLog (P D) + 2 * L
  linarith only [h₁, h₂, hcap, hent]

end Percolation.BondChain
