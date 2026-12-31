/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.ForwardAllowance
public import Percolation.Undecidability.Chain.Screens.Permission

/-!
# The two cases on the diagonal

See `GUIDE.md` §10. If a screen has no incident edge, its two contributions cancel. If
both screens have edges, the weak probes are independent on breaks or have no incident edges.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

private theorem localBreakRatio_insert_no_edges_right (C : SerialChain (Fin 6))
    {s : Fin C.len} {p₀ : Fin 6}
    (hno : ∀ e, Sum.inr (Sum.inl p₀) ∉ (C.stages s).net.members e)
    (L R : Finset (Fin 6)) :
    C.localBreakRatio s L (insert p₀ R) = C.localBreakRatio s L R := by
  rw [localBreakRatio_eq_div, localBreakRatio_eq_div]
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.mem_insert]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases hi : i = p₀
  · subst hi
    simp [not_hit_of_no_edges (C.stages s) true hno ω]
  · simp [hi]

private theorem localBreakRatio_insert_no_edges_left (C : SerialChain (Fin 6))
    {s : Fin C.len} {p₀ : Fin 6}
    (hno : ∀ e, Sum.inr (Sum.inl p₀) ∉ (C.stages s).net.members e)
    (L R : Finset (Fin 6)) :
    C.localBreakRatio s (insert p₀ L) R = C.localBreakRatio s L R := by
  rw [localBreakRatio_eq_div, localBreakRatio_eq_div]
  congr 2
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.mem_insert]
  refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun i => ?_
  by_cases hi : i = p₀
  · subst hi
    simp [not_hit_of_no_edges (C.stages s) false hno ω]
  · simp [hi]

private theorem singleBreakAllowance_insert_no_edges_right (C : SerialChain (Fin 6))
    {s : Fin C.len} {p₀ : Fin 6}
    (hno : ∀ e, Sum.inr (Sum.inl p₀) ∉ (C.stages s).net.members e)
    (L R : Finset (Fin 6)) (hp₀ : p₀ ∉ R) :
    C.singleBreakAllowance s L (insert p₀ R) =
      (∏ z ∈ Finset.univ.filter (s < ·), ((C.stages z).missProb p₀)⁻¹) *
        C.singleBreakAllowance s L R := by
  rw [SerialChain.singleBreakAllowance, SerialChain.singleBreakAllowance,
    localBreakRatio_insert_no_edges_right C hno L R]
  have hprod :
      (∏ z ∈ Finset.univ.filter (s < ·),
        ∏ i ∈ insert p₀ R, ((C.stages z).missProb i)⁻¹) =
      (∏ z ∈ Finset.univ.filter (s < ·), ((C.stages z).missProb p₀)⁻¹) *
        ∏ z ∈ Finset.univ.filter (s < ·), ∏ i ∈ R, ((C.stages z).missProb i)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => Finset.prod_insert hp₀
  rw [hprod]; ring

private theorem singleBreakAllowance_insert_no_edges_left (C : SerialChain (Fin 6))
    {s : Fin C.len} {p₀ : Fin 6}
    (hno : ∀ e, Sum.inr (Sum.inl p₀) ∉ (C.stages s).net.members e)
    (L R : Finset (Fin 6)) (hp₀ : p₀ ∉ L) :
    C.singleBreakAllowance s (insert p₀ L) R =
      (∏ z ∈ Finset.univ.filter (· < s), ((C.stages z).missProb p₀)⁻¹) *
        C.singleBreakAllowance s L R := by
  rw [SerialChain.singleBreakAllowance, SerialChain.singleBreakAllowance,
    localBreakRatio_insert_no_edges_left C hno L R]
  have hprod :
      (∏ z ∈ Finset.univ.filter (· < s),
        ∏ i ∈ insert p₀ L, ((C.stages z).missProb i)⁻¹) =
      (∏ z ∈ Finset.univ.filter (· < s), ((C.stages z).missProb p₀)⁻¹) *
        ∏ z ∈ Finset.univ.filter (· < s), ∏ i ∈ L, ((C.stages z).missProb i)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun z _ => Finset.prod_insert hp₀
  rw [hprod]; ring

/-- **Diagonal cancellation**: if some screen `sc₀` has no incident bond in
stage `s`, then `P_{s, s} = 0` identically. -/
theorem screenCompP_diag_eq_zero_of_no_edges (C : SerialChain (Fin 6)) {h : ℝ}
    (hh : 0 < h) {s : Fin C.len} (hs : 0 < (C.stages s).breakNoHitsProb)
    (j : Fin 4) (B K : Finset (Fin 4)) {sc₀ : Fin 2}
    (hno : ∀ e, Sum.inr (Sum.inl (screenProbe sc₀)) ∉ (C.stages s).net.members e) :
    screenCompP C h j B K s s = 0 := by
  classical
  set p₀ := screenProbe sc₀
  set cR := ∏ z ∈ Finset.univ.filter (s < ·), ((C.stages z).missProb p₀)⁻¹
  set cL := ∏ z ∈ Finset.univ.filter (· < s), ((C.stages z).missProb p₀)⁻¹
  have hqcancel : C.qHat p₀ * cR * cL = 1 := by
    have hq_s : (C.stages s).missProb p₀ = 1 := missProb_eq_one_of_no_edges (C.stages s) hno
    have hpart : (Finset.univ : Finset (Fin C.len)) =
        Finset.univ.filter (· < s) ∪ ({s} ∪ Finset.univ.filter (s < ·)) := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy z s with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    have hd1 : Disjoint (Finset.univ.filter (· < s)) ({s} ∪ Finset.univ.filter (s < ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton] at hz1 hz2
      rcases hz2 with rfl | hgt
      · exact lt_irrefl _ hz1
      · exact lt_asymm hz1 hgt
    have hd2 : Disjoint ({s} : Finset (Fin C.len)) (Finset.univ.filter (s < ·)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_filter]
      exact fun h => lt_irrefl _ h.2
    have hqsplit : C.qHat p₀ =
        (∏ z ∈ Finset.univ.filter (· < s), (C.stages z).missProb p₀) *
        (∏ z ∈ Finset.univ.filter (s < ·), (C.stages z).missProb p₀) := by
      rw [SerialChain.qHat]
      conv_lhs => rw [hpart]
      rw [Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton, hq_s, one_mul]
    have hLne : (∏ z ∈ Finset.univ.filter (· < s), (C.stages z).missProb p₀) ≠ 0 :=
      (Finset.prod_pos fun z _ => C.missProb_pos z p₀).ne'
    have hRne : (∏ z ∈ Finset.univ.filter (s < ·), (C.stages z).missProb p₀) ≠ 0 :=
      (Finset.prod_pos fun z _ => C.missProb_pos z p₀).ne'
    simp only [cR, cL, Finset.prod_inv_distrib]
    rw [hqsplit]
    field_simp [hLne, hRne]
  have hpair : ∀ T : Finset (Fin 2), sc₀ ∉ T →
      (-1 : ℝ) ^ (insert sc₀ T).card * C.qHatSet ((insert sc₀ T).image screenProbe) *
          screenBilin h (C.qHat (weakProbe j))
            (armLComp C h s B (insert sc₀ T) none) (armLComp C h s B (insert sc₀ T) (some j))
            (armRComp C h s K (insert sc₀ T) none) (armRComp C h s K (insert sc₀ T) (some j)) =
      -((-1 : ℝ) ^ T.card * C.qHatSet (T.image screenProbe) *
          screenBilin h (C.qHat (weakProbe j))
            (armLComp C h s B T none) (armLComp C h s B T (some j))
            (armRComp C h s K T none) (armRComp C h s K T (some j))) := by
    intro T hsc₀
    have hp₀T : p₀ ∉ T.image screenProbe := fun h => by
      obtain ⟨sc, hscT, hsc⟩ := Finset.mem_image.1 h
      exact hsc₀ (screenProbe_injective hsc ▸ hscT)
    have hp₀jT : p₀ ∉ insert (weakProbe j) (T.image screenProbe) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨(weakProbe_ne_screenProbe j sc₀).symm, hp₀T⟩
    have himg : (insert sc₀ T).image screenProbe = insert p₀ (T.image screenProbe) :=
      Finset.image_insert screenProbe sc₀ T
    have hL0 : armLComp C h s B (insert sc₀ T) none = cR * armLComp C h s B T none := by
      rw [armL_ie_empty C h hs B (insert sc₀ T), armL_ie_empty C h hs B T, himg]
      have hs1 : ∑ L' ∈ (B.image weakProbe).powerset,
          (-1 : ℝ) ^ (B.card - L'.card) *
            C.singleBreakAllowance s L' (insert p₀ (T.image screenProbe)) =
          cR * ∑ L' ∈ (B.image weakProbe).powerset,
            (-1 : ℝ) ^ (B.card - L'.card) *
              C.singleBreakAllowance s L' (T.image screenProbe) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun L' _ => ?_
        rw [singleBreakAllowance_insert_no_edges_right C hno L' (T.image screenProbe) hp₀T]
        ring
      rw [hs1, mul_div_assoc]
    have hL1 : armLComp C h s B (insert sc₀ T) (some j) = cR * armLComp C h s B T (some j) := by
      have hadd1 := armL_ie_add_prime C hh hs j B (insert sc₀ T)
      have hadd0 := armL_ie_add_prime C hh hs j B T
      rw [himg] at hadd1
      have hcomm : insert (weakProbe j) (insert p₀ (T.image screenProbe)) =
          insert p₀ (insert (weakProbe j) (T.image screenProbe)) := Finset.insert_comm _ _ _
      rw [hcomm] at hadd1
      have hs1 : ∑ L' ∈ (B.image weakProbe).powerset,
          (-1 : ℝ) ^ (B.card - L'.card) *
            C.singleBreakAllowance s L' (insert p₀ (insert (weakProbe j) (T.image screenProbe))) =
          cR * ∑ L' ∈ (B.image weakProbe).powerset,
            (-1 : ℝ) ^ (B.card - L'.card) *
              C.singleBreakAllowance s L' (insert (weakProbe j) (T.image screenProbe)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun L' _ => ?_
        rw [singleBreakAllowance_insert_no_edges_right C hno L' _ hp₀jT]
        ring
      rw [hs1, mul_div_assoc, ← hadd0, hL0] at hadd1
      have hmul : h * armLComp C h s B (insert sc₀ T) (some j) =
          h * (cR * armLComp C h s B T (some j)) := by linarith only [hadd1]
      exact mul_left_cancel₀ hh.ne' hmul
    have hR0 : armRComp C h s K (insert sc₀ T) none = cL * armRComp C h s K T none := by
      rw [armR_ie_empty C h hs K (insert sc₀ T), armR_ie_empty C h hs K T, himg]
      have hs1 : ∑ R' ∈ (K.image weakProbe).powerset,
          (-1 : ℝ) ^ (K.card - R'.card) *
            C.singleBreakAllowance s (insert p₀ (T.image screenProbe)) R' =
          cL * ∑ R' ∈ (K.image weakProbe).powerset,
            (-1 : ℝ) ^ (K.card - R'.card) *
              C.singleBreakAllowance s (T.image screenProbe) R' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R' _ => ?_
        rw [singleBreakAllowance_insert_no_edges_left C hno (T.image screenProbe) R' hp₀T]
        ring
      rw [hs1, mul_div_assoc]
    have hR1 : armRComp C h s K (insert sc₀ T) (some j) = cL * armRComp C h s K T (some j) := by
      have hadd1 := armR_ie_add_prime C hh hs j K (insert sc₀ T)
      have hadd0 := armR_ie_add_prime C hh hs j K T
      rw [himg] at hadd1
      have hcomm : insert (weakProbe j) (insert p₀ (T.image screenProbe)) =
          insert p₀ (insert (weakProbe j) (T.image screenProbe)) := Finset.insert_comm _ _ _
      rw [hcomm] at hadd1
      have hs1 : ∑ R' ∈ (K.image weakProbe).powerset,
          (-1 : ℝ) ^ (K.card - R'.card) *
            C.singleBreakAllowance s (insert p₀ (insert (weakProbe j) (T.image screenProbe))) R' =
          cL * ∑ R' ∈ (K.image weakProbe).powerset,
            (-1 : ℝ) ^ (K.card - R'.card) *
              C.singleBreakAllowance s (insert (weakProbe j) (T.image screenProbe)) R' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun R' _ => ?_
        rw [singleBreakAllowance_insert_no_edges_left C hno _ R' hp₀jT]
        ring
      rw [hs1, mul_div_assoc, ← hadd0, hR0] at hadd1
      have hmul : h * armRComp C h s K (insert sc₀ T) (some j) =
          h * (cL * armRComp C h s K T (some j)) := by linarith only [hadd1]
      exact mul_left_cancel₀ hh.ne' hmul
    have hqT : C.qHatSet ((insert sc₀ T).image screenProbe) =
        C.qHat p₀ * C.qHatSet (T.image screenProbe) := by
      rw [himg, SerialChain.qHatSet, Finset.prod_insert hp₀T, SerialChain.qHatSet]
    have hbilin : screenBilin h (C.qHat (weakProbe j))
        (cR * armLComp C h s B T none) (cR * armLComp C h s B T (some j))
        (cL * armRComp C h s K T none) (cL * armRComp C h s K T (some j)) =
        cR * cL * screenBilin h (C.qHat (weakProbe j))
          (armLComp C h s B T none) (armLComp C h s B T (some j))
          (armRComp C h s K T none) (armRComp C h s K T (some j)) := by
      simp only [screenBilin]; ring
    rw [Finset.card_insert_of_notMem hsc₀, pow_succ, hqT, hL0, hL1, hR0, hR1, hbilin]
    calc (-1 : ℝ) ^ T.card * (-1) * (C.qHat p₀ * C.qHatSet (T.image screenProbe)) *
          (cR * cL * screenBilin h (C.qHat (weakProbe j))
            (armLComp C h s B T none) (armLComp C h s B T (some j))
            (armRComp C h s K T none) (armRComp C h s K T (some j)))
        = -((C.qHat p₀ * cR * cL) * ((-1 : ℝ) ^ T.card * C.qHatSet (T.image screenProbe) *
            screenBilin h (C.qHat (weakProbe j))
              (armLComp C h s B T none) (armLComp C h s B T (some j))
              (armRComp C h s K T none) (armRComp C h s K T (some j)))) := by ring
      _ = _ := by rw [hqcancel, one_mul]
  have hsum_pair : ∀ (sc₁ : Fin 2) (hne : sc₀ ≠ sc₁),
      (Finset.univ : Finset (Finset (Fin 2))) =
        {∅, {sc₁}, insert sc₀ ∅, insert sc₀ {sc₁}} →
      screenCompP C h j B K s s = 0 := by
    intro sc₁ hne hall
    have hp1 := hpair ∅ (by simp)
    have hp2 := hpair {sc₁} (by simp [hne])
    have hnd1 : (∅ : Finset (Fin 2)) ∉
        ({{sc₁}, insert sc₀ ∅, insert sc₀ {sc₁}} : Finset (Finset (Fin 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(Finset.singleton_nonempty sc₁).ne_empty.symm,
        (Finset.insert_nonempty _ _).ne_empty.symm,
        (Finset.insert_nonempty _ _).ne_empty.symm⟩
    have hnd2 : ({sc₁} : Finset (Fin 2)) ∉
        ({insert sc₀ ∅, insert sc₀ {sc₁}} : Finset (Finset (Fin 2))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        · have := Finset.ext_iff.1 h sc₀; simp [hne] at this
    have hnd3 : insert sc₀ (∅ : Finset (Fin 2)) ∉
        ({insert sc₀ {sc₁}} : Finset (Finset (Fin 2))) := by
      simp only [Finset.mem_singleton]
      intro h; have := Finset.ext_iff.1 h sc₁; simp [hne.symm] at this
    rw [screenCompP, hall, Finset.sum_insert hnd1, Finset.sum_insert hnd2,
      Finset.sum_insert hnd3, Finset.sum_singleton]
    linarith only [hp1, hp2]
  fin_cases sc₀
  · exact hsum_pair 1 (by decide) (by decide)
  · exact hsum_pair 0 (by decide) (by decide)

/-- If both screens are incident, the local covariances vanish and permissions leave the weak
rates unchanged. -/
theorem diag_case_both_screens (C : SerialChain (Fin 6)) (h : ℝ) {s : Fin C.len}
    (hs : 0 < (C.stages s).breakNoHitsProb)
    (he0 : ∃ e, Sum.inr (Sum.inl (screenProbe 0)) ∈ (C.stages s).net.members e)
    (he1 : ∃ e, Sum.inr (Sum.inl (screenProbe 1)) ∈ (C.stages s).net.members e) :
    (∀ i k : Fin 4, i ≠ k → ∀ u v : Bool, localOrientCov C h s i k u v = 0) ∧
    (∀ j : Fin 4, ∀ T : Finset (Fin 2),
      cumYScreenR C h j s T = cumY C h j s ∧ cumXScreenL C h j s T = cumX C h j s) := by
  rcases C.stage_kind s with hP | hE
  · refine ⟨fun i k hik u v => isParallel_localOrientCov_eq_zero C h s hP hs hik u v,
      fun j T => ?_⟩
    · rw [← cumYScreenR_empty C h j s, ← cumXScreenL_empty C h j s]
      constructor
      · unfold cumYScreenR permRate
        rw [← div_div, ← div_div, isParallel_screenPerm_hit_eq C hP hs true T j true,
          isParallel_screenPerm_hit_eq C hP hs true ∅ j true]
      · unfold cumXScreenL permRate
        rw [← div_div, ← div_div, isParallel_screenPerm_hit_eq C hP hs false T j false,
          isParallel_screenPerm_hit_eq C hP hs false ∅ j false]
  · obtain ⟨i₀, j₀, hij₀, hno⟩ := hE
    obtain ⟨e0, he0⟩ := he0
    obtain ⟨e1, he1⟩ := he1
    have h0_mem : screenProbe 0 = i₀ ∨ screenProbe 0 = j₀ := by
      by_contra hnot; push Not at hnot; exact hno (screenProbe 0) hnot.1 hnot.2 e0 he0
    have h1_mem : screenProbe 1 = i₀ ∨ screenProbe 1 = j₀ := by
      by_contra hnot; push Not at hnot; exact hno (screenProbe 1) hnot.1 hnot.2 e1 he1
    have hweak_no : ∀ a : Fin 4, ∀ e,
        Sum.inr (Sum.inl (weakProbe a)) ∉ (C.stages s).net.members e := by
      intro a e
      have hne0 : weakProbe a ≠ i₀ := by
        rcases h0_mem with h0 | h0 <;> rcases h1_mem with h1 | h1
        · exact absurd (h0.trans h1.symm) (by decide)
        · rw [← h0]; exact weakProbe_ne_screenProbe a 0
        · rw [← h1]; exact weakProbe_ne_screenProbe a 1
        · exact absurd (h0.trans h1.symm) (by decide)
      have hne1 : weakProbe a ≠ j₀ := by
        rcases h0_mem with h0 | h0 <;> rcases h1_mem with h1 | h1
        · exact absurd (h0.trans h1.symm) (by decide)
        · rw [← h1]; exact weakProbe_ne_screenProbe a 1
        · rw [← h0]; exact weakProbe_ne_screenProbe a 0
        · exact absurd (h0.trans h1.symm) (by decide)
      exact hno (weakProbe a) hne0 hne1 e
    have hzero_set : ∀ (P : (Fin (C.stages s).numEdges → Bool) → Prop),
        (∀ ω, ¬P ω) → bernProb (C.stages s).bias {ω | P ω} = 0 := fun P hP => by
      have : {ω | P ω} = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ω hω => hP ω hω
      rw [this, bernProb_empty]
    refine ⟨fun i k _ u v => ?_, fun j T => ?_⟩
    · exact localOrientCov_eq_zero_of_miss C h s
        (fun ω => (stage_not_hitsEnd_of_not_mem _ _ (hweak_no i) ω).2.2) k u v
    · have hzero (b : Bool) (U : Finset (Fin 2)) : permRate C h s b U j b = 0 := by
        rw [permRate, hzero_set _ (fun ω hω => not_hit_of_no_edges (C.stages s) b
          (hweak_no j) ω hω.2), zero_div]
      rw [← cumYScreenR_empty C h j s, ← cumXScreenL_empty C h j s]
      simp only [cumYScreenR, cumXScreenL, hzero, and_self]

end Percolation.BondChain.Screens
