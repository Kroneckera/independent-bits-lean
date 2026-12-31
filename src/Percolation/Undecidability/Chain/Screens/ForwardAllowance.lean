/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Chain.Screens.ArmInclusion

/-!
# Exact cancellation on the forward triangle

See `GUIDE.md` §10. Inclusion-exclusion over the two screens and the distinguished weak
probe selects the middle triple between two ordered breaks. The resulting mass cancels the
bilinear product of the two arms.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondChain.Screens

/-- Valid exterior pair `(B, K)` for weak probe `j`: either `K = ∅` (`j ∉ B`), or both `B, K`
are singletons avoiding `j` (possibly `B = K = {i}`). -/
def ValidExt (j : Fin 4) (B K : Finset (Fin 4)) : Prop :=
  j ∉ B ∧ j ∉ K ∧ (K = ∅ ∨ (B.card = 1 ∧ K.card = 1))

/-- The middle triple consists of the two screens and the distinguished weak probe. -/
def screenTriple (j : Fin 4) : Finset (Fin 6) :=
  {screenProbe 0, screenProbe 1, weakProbe j}

/-- The middle triple has three distinct labels. -/
theorem card_screenTriple (j : Fin 4) : (screenTriple j).card = 3 := by
  have h01 : screenProbe 0 ≠ screenProbe 1 := fun h => by
    have := screenProbe_injective h; exact absurd this (by decide)
  have h0j : screenProbe 0 ≠ weakProbe j := (weakProbe_ne_screenProbe j 0).symm
  have h1j : screenProbe 1 ≠ weakProbe j := (weakProbe_ne_screenProbe j 1).symm
  rw [screenTriple, Finset.card_insert_of_notMem (by simp [h01, h0j]),
    Finset.card_insert_of_notMem (by simp [h1j]), Finset.card_singleton]

/-- Exterior weak sets avoiding the distinguished probe miss the middle triple. -/
theorem disjoint_screenTriple_weakImage {j : Fin 4} {S : Finset (Fin 4)} (hj : j ∉ S) :
    Disjoint (screenTriple j) (S.image weakProbe) := by
  rw [Finset.disjoint_left]
  intro p hp hS
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hS
  simp only [screenTriple, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with h | h | h
  · exact weakProbe_ne_screenProbe i 0 h
  · exact weakProbe_ne_screenProbe i 1 h
  · exact hj (weakProbe_injective h ▸ hi)

open scoped Classical in
private theorem twoBreakAllowance_eq_segHits (C : SerialChain (Fin 6)) {s t : Fin C.len}
    (hst : s < t) (L J R : Finset (Fin 6)) :
    C.twoBreakAllowance s t L J R =
      ∑ r : Fin C.len → StageOutcome (Fin 6),
        if (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧
           leftSegHits r s ⊆ L ∧ midSegHits r s t ⊆ J ∧ rightSegHits r t ⊆ R then
          C.compLayer 2 r
        else 0 := by
  classical
  unfold SerialChain.twoBreakAllowance
  refine Finset.sum_congr rfl fun r _ => ?_
  have hiff :
      ((∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧
        (∀ z < s, match r z with | .intact H => H ⊆ L | _ => False) ∧
        (∀ z, s < z → z < t → match r z with | .intact H => H ⊆ J | _ => False) ∧
        (∀ z, t < z → match r z with | .intact H => H ⊆ R | _ => False) ∧
        (match r s with | .broken Ls Rs none => Ls ⊆ L ∧ Rs ⊆ J | _ => False) ∧
        (match r t with | .broken Lt Rt none => Lt ⊆ J ∧ Rt ⊆ R | _ => False)) ↔
      ((∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧
        leftSegHits r s ⊆ L ∧ midSegHits r s t ⊆ J ∧ rightSegHits r t ⊆ R) := by
    constructor
    · rintro ⟨hbrk, hL, hM, hR, hs_ok, ht_ok⟩
      refine ⟨hbrk, fun z => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · rcases lt_trichotomy z s with hzs | heq | hsz
        · have h := hL z hzs; cases hrz : r z with
          | intact _ => trivial
          | broken _ _ _ => rw [hrz] at h; exact h.elim
        · subst heq
          cases hrs : r z with
          | intact _ => rw [hrs] at hs_ok; exact hs_ok.elim
          | broken _ _ fp => cases fp with
            | none => trivial
            | some _ => rw [hrs] at hs_ok; exact hs_ok.elim
        · rcases lt_trichotomy z t with hzt | heq | htz
          · have h := hM z hsz hzt; cases hrz : r z with
            | intact _ => trivial
            | broken _ _ _ => rw [hrz] at h; exact h.elim
          · subst heq
            cases hrt : r z with
            | intact _ => rw [hrt] at ht_ok; exact ht_ok.elim
            | broken _ _ fp => cases fp with
              | none => trivial
              | some _ => rw [hrt] at ht_ok; exact ht_ok.elim
          · have h := hR z htz; cases hrz : r z with
            | intact _ => trivial
            | broken _ _ _ => rw [hrz] at h; exact h.elim
      · simp only [leftSegHits, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨z, hzs, hz⟩ | hs'
        · have h := hL z hzs; cases hrz : r z with
          | intact H => rw [hrz] at h hz; exact h hz
          | broken _ _ _ => rw [hrz] at hz; exact hz.elim
        · cases hrs : r s with
          | intact _ => rw [hrs] at hs'; exact hs'.elim
          | broken Ls Rs fp => cases fp with
            | none => rw [hrs] at hs_ok hs'; exact hs_ok.1 hs'
            | some _ => rw [hrs] at hs_ok; exact hs_ok.elim
      · simp only [midSegHits, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with hs' | ⟨z, hsz, hzt, hz⟩ | ht'
        · cases hrs : r s with
          | intact _ => rw [hrs] at hs'; exact hs'.elim
          | broken Ls Rs fp => cases fp with
            | none => rw [hrs] at hs_ok hs'; exact hs_ok.2 hs'
            | some _ => rw [hrs] at hs_ok; exact hs_ok.elim
        · have h := hM z hsz hzt; cases hrz : r z with
          | intact H => rw [hrz] at h hz; exact h hz
          | broken _ _ _ => rw [hrz] at hz; exact hz.elim
        · cases hrt : r t with
          | intact _ => rw [hrt] at ht'; exact ht'.elim
          | broken Lt Rt fp => cases fp with
            | none => rw [hrt] at ht_ok ht'; exact ht_ok.1 ht'
            | some _ => rw [hrt] at ht_ok; exact ht_ok.elim
      · simp only [rightSegHits, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨z, htz, hz⟩ | ht'
        · have h := hR z htz; cases hrz : r z with
          | intact H => rw [hrz] at h hz; exact h hz
          | broken _ _ _ => rw [hrz] at hz; exact hz.elim
        · cases hrt : r t with
          | intact _ => rw [hrt] at ht'; exact ht'.elim
          | broken Lt Rt fp => cases fp with
            | none => rw [hrt] at ht_ok ht'; exact ht_ok.2 ht'
            | some _ => rw [hrt] at ht_ok; exact ht_ok.elim
    · rintro ⟨hbrk, hfp, hLsub, hMsub, hRsub⟩
      refine ⟨hbrk, fun z hzs => ?_, fun z hsz hzt => ?_, fun z htz => ?_, ?_, ?_⟩
      · have hnb : (r z).isBroken = false := by simp [hbrk z, hzs.ne, (hzs.trans hst).ne]
        cases hrz : r z with
        | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
        | intact H => exact fun i hi => hLsub (by
            simp only [leftSegHits, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl ⟨z, hzs, by simp [hrz, hi]⟩)
      · have hnb : (r z).isBroken = false := by simp [hbrk z, hsz.ne', hzt.ne]
        cases hrz : r z with
        | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
        | intact H => exact fun i hi => hMsub (by
            simp only [midSegHits, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr (Or.inl ⟨z, hsz, hzt, by simp [hrz, hi]⟩))
      · have hnb : (r z).isBroken = false := by simp [hbrk z, (hst.trans htz).ne', htz.ne']
        cases hrz : r z with
        | broken _ _ _ => simp [hrz, StageOutcome.isBroken] at hnb
        | intact H => exact fun i hi => hRsub (by
            simp only [rightSegHits, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inl ⟨z, htz, by simp [hrz, hi]⟩)
      · have hb : (r s).isBroken = true := by simp [hbrk s]
        cases hrs : r s with
        | intact _ => simp [hrs, StageOutcome.isBroken] at hb
        | broken Ls Rs fp => cases fp with
          | some _ => have := hfp s; simp [hrs] at this
          | none =>
            exact ⟨fun i hi => hLsub (by
                simp only [leftSegHits, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Or.inr (by simp [hrs, hi])),
              fun i hi => hMsub (by
                simp only [midSegHits, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Or.inl (by simp [hrs, hi]))⟩
      · have hb : (r t).isBroken = true := by simp [hbrk t]
        cases hrt : r t with
        | intact _ => simp [hrt, StageOutcome.isBroken] at hb
        | broken Lt Rt fp => cases fp with
          | some _ => have := hfp t; simp [hrt] at this
          | none =>
            exact ⟨fun i hi => hMsub (by
                simp only [midSegHits, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Or.inr (Or.inr (by simp [hrt, hi]))),
              fun i hi => hRsub (by
                simp only [rightSegHits, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Or.inr (by simp [hrt, hi]))⟩
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    have h1' : (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧
        (∀ z < s, match r z with | .intact H => H ⊆ L | _ => False) ∧
        (∀ z, s < z → z < t → match r z with | .intact H => H ⊆ J | _ => False) ∧
        (∀ z, t < z → match r z with | .intact H => H ⊆ R | _ => False) ∧
        (match r s with | .broken Ls Rs none => Ls ⊆ L ∧ Rs ⊆ J | _ => False) ∧
        (match r t with | .broken Lt Rt none => Lt ⊆ J ∧ Rt ⊆ R | _ => False) := by
      refine ⟨h1.1, fun z h => ?_, fun z h h' => ?_, fun z h => ?_, ?_, ?_⟩
      · have hx := h1.2.1 z h; cases hrz : r z <;> rw [hrz] at hx <;> exact hx
      · have hx := h1.2.2.1 z h h'; cases hrz : r z <;> rw [hrz] at hx <;> exact hx
      · have hx := h1.2.2.2.1 z h; cases hrz : r z <;> rw [hrz] at hx <;> exact hx
      · have hx := h1.2.2.2.2.1; cases h' : r s with
        | intact _ => rw [h'] at hx; exact hx
        | broken _ _ fp => rw [h'] at hx; cases fp <;> exact hx
      · have hx := h1.2.2.2.2.2; cases h' : r t with
        | intact _ => rw [h'] at hx; exact hx
        | broken _ _ fp => rw [h'] at hx; cases fp <;> exact hx
    exact h2 (hiff.1 h1')
  · exfalso
    have h2' := hiff.2 h2
    refine h1 ⟨h2'.1, fun z h => ?_, fun z h h' => ?_, fun z h => ?_, ?_, ?_⟩
    · have hx := h2'.2.1 z h; cases hrz : r z <;> rw [hrz] at hx <;> exact hx
    · have hx := h2'.2.2.1 z h h'; cases hrz : r z <;> rw [hrz] at hx <;> exact hx
    · have hx := h2'.2.2.2.1 z h; cases hrz : r z <;> rw [hrz] at hx <;> exact hx
    · have hx := h2'.2.2.2.2.1; cases h' : r s with
      | intact _ => rw [h'] at hx; exact hx
      | broken _ _ fp => rw [h'] at hx; cases fp <;> exact hx
    · have hx := h2'.2.2.2.2.2; cases h' : r t with
      | intact _ => rw [h'] at hx; exact hx
      | broken _ _ fp => rw [h'] at hx; cases fp <;> exact hx
  · rfl

private theorem sum_powerset_screenTriple (j : Fin 4) (F : Finset (Fin 6) → ℝ) :
    ∑ J' ∈ (screenTriple j).powerset, F J' =
      ∑ T : Finset (Fin 2),
        (F (T.image screenProbe) + F (insert (weakProbe j) (T.image screenProbe))) := by
  classical
  have hdisj_part : Disjoint
      ((Finset.univ : Finset (Finset (Fin 2))).image (fun T => T.image screenProbe))
      ((Finset.univ : Finset (Finset (Fin 2))).image
        (fun T => insert (weakProbe j) (T.image screenProbe))) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    obtain ⟨T₁, _, rfl⟩ := Finset.mem_image.1 hS1
    obtain ⟨T₂, _, heq⟩ := Finset.mem_image.1 hS2
    have hmem : weakProbe j ∈ T₁.image screenProbe := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    obtain ⟨sc, _, hsc⟩ := Finset.mem_image.1 hmem
    exact weakProbe_ne_screenProbe j sc hsc.symm
  have hpow : (screenTriple j).powerset =
      ((Finset.univ : Finset (Finset (Fin 2))).image (fun T => T.image screenProbe)) ∪
      ((Finset.univ : Finset (Finset (Fin 2))).image
        (fun T => insert (weakProbe j) (T.image screenProbe))) := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hsub
      set T : Finset (Fin 2) := Finset.univ.filter fun sc => screenProbe sc ∈ S
      have hS_sc : ∀ sc : Fin 2, screenProbe sc ∈ S ↔ sc ∈ T := fun sc => by simp [T]
      by_cases hj : weakProbe j ∈ S
      · right
        refine ⟨T, Finset.ext fun p => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_image]
        rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
        · constructor
          · rintro (heq | ⟨sc, _, hsc⟩)
            · exact heq ▸ hj
            · exact absurd hsc.symm (weakProbe_ne_screenProbe i sc)
          · intro hp
            have hmem := hsub hp
            simp only [screenTriple, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · exact absurd h (weakProbe_ne_screenProbe i 0)
            · exact absurd h (weakProbe_ne_screenProbe i 1)
            · exact Or.inl h
        · constructor
          · rintro (heq | ⟨sc', hsc'T, hsc'⟩)
            · exact absurd heq.symm (weakProbe_ne_screenProbe j sc)
            · exact hsc' ▸ (hS_sc sc').2 hsc'T
          · intro hp
            exact Or.inr ⟨sc, (hS_sc sc).1 hp, rfl⟩
      · left
        refine ⟨T, Finset.ext fun p => ?_⟩
        simp only [Finset.mem_image]
        rcases probe_eq_weak_or_screen p with ⟨i, rfl⟩ | ⟨sc, rfl⟩
        · constructor
          · rintro ⟨sc, _, hsc⟩; exact absurd hsc.symm (weakProbe_ne_screenProbe i sc)
          · intro hp
            have hmem := hsub hp
            simp only [screenTriple, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · exact absurd h (weakProbe_ne_screenProbe i 0)
            · exact absurd h (weakProbe_ne_screenProbe i 1)
            · exact absurd (h ▸ hp) hj
        · constructor
          · rintro ⟨sc', hsc'T, hsc'⟩; exact hsc' ▸ (hS_sc sc').2 hsc'T
          · intro hp; exact ⟨sc, (hS_sc sc).1 hp, rfl⟩
    · rintro (⟨T, rfl⟩ | ⟨T, rfl⟩) p hp
      · obtain ⟨sc, _, rfl⟩ := Finset.mem_image.1 hp
        fin_cases sc <;> simp [screenTriple]
      · rcases Finset.mem_insert.1 hp with rfl | hp'
        · simp [screenTriple]
        · obtain ⟨sc, _, rfl⟩ := Finset.mem_image.1 hp'
          fin_cases sc <;> simp [screenTriple]
  have hinj1 : Function.Injective (fun T : Finset (Fin 2) => T.image screenProbe) := by
    intro T₁ T₂ h
    ext sc
    have h1 := Finset.ext_iff.1 h (screenProbe sc)
    simp only [Finset.mem_image, screenProbe_injective.eq_iff, exists_eq_right] at h1
    exact h1
  have hinj2 : Function.Injective
      (fun T : Finset (Fin 2) => insert (weakProbe j) (T.image screenProbe)) := by
    intro T₁ T₂ h
    ext sc
    have h1 := Finset.ext_iff.1 h (screenProbe sc)
    simp only [Finset.mem_insert, Finset.mem_image, screenProbe_injective.eq_iff,
      exists_eq_right] at h1
    have hne : screenProbe sc ≠ weakProbe j := (weakProbe_ne_screenProbe j sc).symm
    simpa only [hne, false_or] using h1
  rw [hpow, Finset.sum_union hdisj_part, Finset.sum_image (fun _ _ _ _ h => hinj1 h),
    Finset.sum_image (fun _ _ _ _ h => hinj2 h), ← Finset.sum_add_distrib]

open scoped Classical in
private theorem exact_hits_two_breaks (C : SerialChain (Fin 6)) {s t : Fin C.len} (hst : s < t)
    (L₀ J₀ R₀ : Finset (Fin 6)) :
    (∑ r : Fin C.len → StageOutcome (Fin 6),
      if (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧
         leftSegHits r s = L₀ ∧ midSegHits r s t = J₀ ∧ rightSegHits r t = R₀ then
        C.compLayer 2 r
      else 0) =
    ∑ J' ∈ J₀.powerset, ∑ L' ∈ L₀.powerset, ∑ R' ∈ R₀.powerset,
      (-1 : ℝ) ^ (J₀.card - J'.card) * (-1 : ℝ) ^ (L₀.card - L'.card) *
        (-1 : ℝ) ^ (R₀.card - R'.card) * C.twoBreakAllowance s t L' J' R' := by
  have hpt : ∀ r : Fin C.len → StageOutcome (Fin 6),
      (if (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧
          leftSegHits r s = L₀ ∧ midSegHits r s t = J₀ ∧ rightSegHits r t = R₀ then
        C.compLayer 2 r
      else 0) =
      ∑ J' ∈ J₀.powerset, ∑ L' ∈ L₀.powerset, ∑ R' ∈ R₀.powerset,
        (-1 : ℝ) ^ (J₀.card - J'.card) * (-1 : ℝ) ^ (L₀.card - L'.card) *
          (-1 : ℝ) ^ (R₀.card - R'.card) *
          (if (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧
              leftSegHits r s ⊆ L' ∧ midSegHits r s t ⊆ J' ∧ rightSegHits r t ⊆ R' then
            C.compLayer 2 r else 0) := by
    intro r
    by_cases hbase : (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r
    · have hfactor :
          (if leftSegHits r s = L₀ then (1 : ℝ) else 0) *
            (if midSegHits r s t = J₀ then (1 : ℝ) else 0) *
            (if rightSegHits r t = R₀ then (1 : ℝ) else 0) * C.compLayer 2 r =
          if (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧
              leftSegHits r s = L₀ ∧ midSegHits r s t = J₀ ∧ rightSegHits r t = R₀ then
            C.compLayer 2 r
          else 0 := by
        by_cases h1 : leftSegHits r s = L₀ <;> by_cases h2 : midSegHits r s t = J₀ <;>
          by_cases h3 : rightSegHits r t = R₀ <;> simp [hbase, h1, h2, h3]
      rw [← hfactor, finset_eq_indicator_ie (leftSegHits r s) L₀,
        finset_eq_indicator_ie (midSegHits r s t) J₀,
        finset_eq_indicator_ie (rightSegHits r t) R₀]
      set sL := ∑ A' ∈ L₀.powerset,
        (-1 : ℝ) ^ (L₀.card - A'.card) * (if leftSegHits r s ⊆ A' then (1 : ℝ) else 0)
      set sJ := ∑ A' ∈ J₀.powerset,
        (-1 : ℝ) ^ (J₀.card - A'.card) * (if midSegHits r s t ⊆ A' then (1 : ℝ) else 0)
      set sR := ∑ A' ∈ R₀.powerset,
        (-1 : ℝ) ^ (R₀.card - A'.card) * (if rightSegHits r t ⊆ A' then (1 : ℝ) else 0)
      have hreord : sL * sJ * sR * C.compLayer 2 r = sJ * (sL * (sR * C.compLayer 2 r)) := by
        ring
      rw [hreord]
      dsimp only [sJ]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun J' _ => ?_
      dsimp only [sL]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L' _ => ?_
      dsimp only [sR]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R' _ => ?_
      by_cases h1 : leftSegHits r s ⊆ L' <;> by_cases h2 : midSegHits r s t ⊆ J' <;>
        by_cases h3 : rightSegHits r t ⊆ R'
      all_goals simp [hbase, h1, h2, h3]
      ring
    · rw [ite_eq_right (fun hx => hbase ⟨hx.1, hx.2.1⟩)]
      symm
      refine Finset.sum_eq_zero fun J' _ => Finset.sum_eq_zero fun L' _ =>
        Finset.sum_eq_zero fun R' _ => ?_
      rw [ite_eq_right (fun hx => hbase ⟨hx.1, hx.2.1⟩), mul_zero]
  rw [Finset.sum_congr rfl fun r _ => hpt r]
  simp_rw [twoBreakAllowance_eq_segHits C hst, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L' _ => ?_
  rw [Finset.sum_comm]

private theorem factor_exterior_sums (C : SerialChain (Fin 6)) {s t : Fin C.len} (hst : s < t)
    (hs : 0 < (C.stages s).breakNoHitsProb) (ht : 0 < (C.stages t).breakNoHitsProb)
    (L₀ R₀ J' : Finset (Fin 6)) :
    (∑ L' ∈ L₀.powerset, ∑ R' ∈ R₀.powerset,
      (-1 : ℝ) ^ (3 - J'.card) * (-1 : ℝ) ^ (L₀.card - L'.card) *
        (-1 : ℝ) ^ (R₀.card - R'.card) * C.twoBreakAllowance s t L' J' R') =
    C.aStar * (C.stages s).alpha * (C.stages t).alpha *
      ((-1 : ℝ) ^ (3 - J'.card) * C.qHatSet J' *
        (∑ L' ∈ L₀.powerset,
          (-1 : ℝ) ^ (L₀.card - L'.card) * C.singleBreakAllowance s L' J') *
        (∑ R' ∈ R₀.powerset,
          (-1 : ℝ) ^ (R₀.card - R'.card) * C.singleBreakAllowance t J' R')) := by
  set K0 := C.aStar * (C.stages s).alpha * (C.stages t).alpha *
    ((-1 : ℝ) ^ (3 - J'.card) * C.qHatSet J')
  have hrhs_eq :
      C.aStar * (C.stages s).alpha * (C.stages t).alpha *
        ((-1 : ℝ) ^ (3 - J'.card) * C.qHatSet J' *
          (∑ L' ∈ L₀.powerset,
            (-1 : ℝ) ^ (L₀.card - L'.card) * C.singleBreakAllowance s L' J') *
          (∑ R' ∈ R₀.powerset,
            (-1 : ℝ) ^ (R₀.card - R'.card) * C.singleBreakAllowance t J' R')) =
      K0 * (∑ L' ∈ L₀.powerset,
          (-1 : ℝ) ^ (L₀.card - L'.card) * C.singleBreakAllowance s L' J') *
        (∑ R' ∈ R₀.powerset,
          (-1 : ℝ) ^ (R₀.card - R'.card) * C.singleBreakAllowance t J' R') := by
    simp only [K0]; ring
  rw [hrhs_eq, Finset.mul_sum (s := L₀.powerset), Finset.sum_mul]
  refine Finset.sum_congr rfl fun L' hL' => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R' hR' => ?_
  rw [C.twoBreakAllowance_eq hst hs ht L' J' R']
  simp only [K0]; ring

open scoped Classical in
/-- **Exact forward subtraction**: at `s < t`, the two-break comparison weight
of exact segment hits `(B, {c, d, j}, K)` equals `-A_* α_s α_t h^(|B| + |K| + 1) P_{s, t}`. -/
theorem screenCompP_eq_neg_twoBreak (C : SerialChain (Fin 6)) {h : ℝ} (hh : 0 < h)
    {s t : Fin C.len} (hst : s < t)
    (hs : 0 < (C.stages s).breakNoHitsProb) (ht : 0 < (C.stages t).breakNoHitsProb)
    (j : Fin 4) (B K : Finset (Fin 4)) :
    (∑ r : Fin C.len → StageOutcome (Fin 6),
      if (∀ z, (r z).isBroken = decide (z = s ∨ z = t)) ∧ NoFreePairs r ∧
         leftSegHits r s = B.image weakProbe ∧
         midSegHits r s t = screenTriple j ∧
         rightSegHits r t = K.image weakProbe then
        C.compLayer 2 r
      else 0) =
      -(C.aStar * (C.stages s).alpha * (C.stages t).alpha *
        h ^ (B.card + K.card + 1) * screenCompP C h j B K s t) := by
  classical
  set L₀ := B.image weakProbe
  set J₀ := screenTriple j
  set R₀ := K.image weakProbe
  have hcardB : L₀.card = B.card := Finset.card_image_of_injective B weakProbe_injective
  have hcardK : R₀.card = K.card := Finset.card_image_of_injective K weakProbe_injective
  have hcardJ : J₀.card = 3 := card_screenTriple j
  rw [exact_hits_two_breaks C hst L₀ J₀ R₀, hcardJ]
  rw [sum_congr rfl fun J' _ => factor_exterior_sums C hst hs ht L₀ R₀ J',
    ← mul_sum, sum_powerset_screenTriple j, hcardB, hcardK]
  rw [screenCompP, ← neg_mul, Finset.mul_sum]
  have hsign1 (T : Finset (Fin 2)) : (-1 : ℝ) ^ (3 - (T.image screenProbe).card) =
      -((-1 : ℝ) ^ T.card) := by
    rw [Finset.card_image_of_injective T screenProbe_injective]
    have hle : T.card ≤ 2 := (Finset.card_le_univ T).trans_eq (Fintype.card_fin 2)
    interval_cases T.card <;> norm_num
  have hsign2 (T : Finset (Fin 2)) :
      (-1 : ℝ) ^ (3 - (insert (weakProbe j) (T.image screenProbe)).card) =
      (-1 : ℝ) ^ T.card := by
    have hnot : weakProbe j ∉ T.image screenProbe := by
      intro h; obtain ⟨sc, _, hsc⟩ := Finset.mem_image.1 h
      exact weakProbe_ne_screenProbe j sc hsc.symm
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective T screenProbe_injective]
    have hle : T.card ≤ 2 := (Finset.card_le_univ T).trans_eq (Fintype.card_fin 2)
    interval_cases T.card <;> norm_num
  have hqhat2 (T : Finset (Fin 2)) :
      C.qHatSet (insert (weakProbe j) (T.image screenProbe)) =
      C.qHat (weakProbe j) * C.qHatSet (T.image screenProbe) := by
    have hnot : weakProbe j ∉ T.image screenProbe := by
      intro h; obtain ⟨sc, _, hsc⟩ := Finset.mem_image.1 h
      exact weakProbe_ne_screenProbe j sc hsc.symm
    rw [SerialChain.qHatSet, Finset.prod_insert hnot, SerialChain.qHatSet]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hL0 := armL_ie_empty C h hs B T
  have hL1 := armL_ie_add_prime C hh hs j B T
  have hR0 := armR_ie_empty C h ht K T
  have hR1 := armR_ie_add_prime C hh ht j K T
  have hSL0 : ∑ L' ∈ L₀.powerset,
      (-1 : ℝ) ^ (B.card - L'.card) * C.singleBreakAllowance s L' (T.image screenProbe) =
      h ^ B.card * armLComp C h s B T none := by
    rw [hL0]; dsimp only [L₀]; field_simp [(pow_pos hh B.card).ne']
  have hSL1 : ∑ L' ∈ L₀.powerset,
      (-1 : ℝ) ^ (B.card - L'.card) *
        C.singleBreakAllowance s L' (insert (weakProbe j) (T.image screenProbe)) =
      h ^ B.card * (armLComp C h s B T none + h * armLComp C h s B T (some j)) := by
    rw [hL1]; dsimp only [L₀]; field_simp [(pow_pos hh B.card).ne']
  have hSR0 : ∑ R' ∈ R₀.powerset,
      (-1 : ℝ) ^ (K.card - R'.card) * C.singleBreakAllowance t (T.image screenProbe) R' =
      h ^ K.card * armRComp C h t K T none := by
    rw [hR0]; dsimp only [R₀]; field_simp [(pow_pos hh K.card).ne']
  have hSR1 : ∑ R' ∈ R₀.powerset,
      (-1 : ℝ) ^ (K.card - R'.card) *
        C.singleBreakAllowance t (insert (weakProbe j) (T.image screenProbe)) R' =
      h ^ K.card * (armRComp C h t K T none + h * armRComp C h t K T (some j)) := by
    rw [hR1]; dsimp only [R₀]; field_simp [(pow_pos hh K.card).ne']
  rw [hsign1 T, hsign2 T, hqhat2 T, hSL0, hSL1, hSR0, hSR1, screenBilin]
  rw [pow_succ, pow_add]
  field_simp [hh.ne']
  ring

end Percolation.BondChain.Screens
