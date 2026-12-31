/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Topology.UnitInterval
public import Percolation.Undecidability.Pair.SiteMain.Scalars.Formulas

/-!
# Unit interval and denominator bounds for the exact scalars

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset PosetLaws
open PosetLaws.PolyList (eval_append eval_const eval_smul eval_sub)
open Percolation.SiteRuler Percolation.SiteStars
open scoped Percolation.Partitions

namespace Percolation.SiteMain

/-! ### Exact scalar membership in `[0, 1]` -/

private theorem exactScalarValLo_mem_Icc {g : ℕ} {H : ℤ} (hH : 1 ≤ H)
    {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    exactScalarValLo g H s x k ∈ Set.Icc (0 : ℝ) 1 := by
  have hH' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hu0 : s * x / (2 * (H : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity [hs.1, hx.1], (div_le_one (by linarith)).2
      (by linarith [(unitInterval.mul_mem hs hx).2])⟩
  have hug : (s * x / (2 * (H : ℝ))) ^ g ∈ Set.Icc (0 : ℝ) 1 :=
    pow_mem (S := unitInterval.submonoid) hu0 g
  have ha : ((s * x / (2 * (H : ℝ))) ^ g) ^ (2 ^ 22) ∈ Set.Icc (0 : ℝ) 1 :=
    pow_mem (S := unitInterval.submonoid) hug _
  have ht : (((s * x / (2 * (H : ℝ))) ^ g) ^ (2 ^ 22)) ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    pow_mem (S := unitInterval.submonoid) ha 2
  have htg : ((((s * x / (2 * (H : ℝ))) ^ g) ^ (2 ^ 22)) ^ 2) ^ g ∈ Set.Icc (0 : ℝ) 1 :=
    pow_mem (S := unitInterval.submonoid) ht g
  have h1mt : 1 - (((s * x / (2 * (H : ℝ))) ^ g) ^ (2 ^ 22)) ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  unfold exactScalarValLo; dsimp only
  by_cases h0 : k = 0; · simp only [h0, ↓reduceIte]; exact hs
  simp only [h0, ↓reduceIte]
  by_cases h1 : k = 1; · simp only [h1, ↓reduceIte]; exact hx
  simp only [h1, ↓reduceIte]
  by_cases h2 : k = 2; · simp only [h2, ↓reduceIte]; exact hu0
  simp only [h2, ↓reduceIte]
  by_cases h3 : k = 3; · simp only [h3, ↓reduceIte]; exact hug
  simp only [h3, ↓reduceIte]
  by_cases h26 : k < 26
  · simp only [h26, ↓reduceIte]; exact pow_mem (S := unitInterval.submonoid) hug _
  simp only [h26, ↓reduceIte]
  by_cases he26 : k = 26; · simp only [he26, ↓reduceIte]; exact ht
  simp only [he26, ↓reduceIte]
  by_cases h27 : k = 27; · simp only [h27, ↓reduceIte]; exact unitInterval.mul_mem ht hs
  simp only [h27, ↓reduceIte]
  by_cases h28 : k = 28; · simp only [h28, ↓reduceIte]; exact htg
  simp only [h28, ↓reduceIte]
  by_cases h45 : k < 45
  · simp only [h45, ↓reduceIte]; exact pow_mem (S := unitInterval.submonoid) hs _
  simp only [h45, ↓reduceIte]
  by_cases h72 : k < 72
  · simp only [h72, ↓reduceIte]; exact pow_mem (S := unitInterval.submonoid) ha _
  simp only [h72, ↓reduceIte]
  by_cases he72 : k = 72
  · simp only [he72, ↓reduceIte]; exact unitInterval.mul_mem htg (pow_mem (S :=
      unitInterval.submonoid) ha _)
  simp only [he72, ↓reduceIte]
  by_cases h465 : k < 465
  · simp only [h465, ↓reduceDIte]; exact pow_mem (S := unitInterval.submonoid) ha _
  simp only [h465, ↓reduceDIte]
  by_cases h473 : k < 473
  · simp only [h473, ↓reduceDIte]; exact unitInterval.mul_mem htg (pow_mem (S :=
      unitInterval.submonoid) ha _)
  simp only [h473, ↓reduceDIte]
  by_cases he473 : k = 473
  · simp only [he473, ↓reduceIte]; exact unitInterval.mul_mem (unitInterval.mul_mem htg (pow_mem
      (S := unitInterval.submonoid) ha _)) (pow_mem (S := unitInterval.submonoid) ha _)
  simp only [he473, ↓reduceIte]
  by_cases h511 : k < 511
  · simp only [h511, ↓reduceIte]; exact unitInterval.mul_mem htg (pow_mem (S :=
      unitInterval.submonoid) ha _)
  simp only [h511, ↓reduceIte]
  by_cases h527 : k < 527
  · simp only [h527, ↓reduceIte]; exact pow_mem (S := unitInterval.submonoid) h1mt _
  · simp only [h527, ↓reduceIte]; exact unitInterval.mul_mem h1mt (unitInterval.mul_mem htg (pow_mem
      (S := unitInterval.submonoid) ha _))

private theorem exactScalarValMid_mem_Icc {g : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    exactScalarValMid g H s x k ∈ Set.Icc (0 : ℝ) 1 := by
  have ha_nn : 0 ≤ exactA g H s x := exactA_nonneg hH hs.1 hx.1
  have ha1 : exactA g H s x ≤ 1 := (exactA_le_small hg hH hs hx).trans (by norm_num)
  have ha : exactA g H s x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_nn, ha1⟩
  have ht : (exactA g H s x) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := pow_mem (S := unitInterval.submonoid) ha 2
  have htg : ((exactA g H s x) ^ 2) ^ g ∈ Set.Icc (0 : ℝ) 1 :=
    pow_mem (S := unitInterval.submonoid) ht g
  have hr : (exactA g H s x) ^ 2000 ∈ Set.Icc (0 : ℝ) 1 :=
    pow_mem (S := unitInterval.submonoid) ha 2000
  have h1mt : 1 - (exactA g H s x) ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1mr : 1 - (exactA g H s x) ^ 2000 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  unfold exactScalarValMid; dsimp only
  by_cases h1 : k < 566
  · simp only [h1, ↓reduceIte]; exact pow_mem (S := unitInterval.submonoid) h1mr _
  simp only [h1, ↓reduceIte]
  by_cases h2 : k < 578
  · simp only [h2, ↓reduceIte]; exact pow_mem (S := unitInterval.submonoid) h1mr _
  simp only [h2, ↓reduceIte]
  by_cases h3 : k < 617
  · simp only [h3, ↓reduceDIte]; exact pow_mem (S := unitInterval.submonoid) h1mr _
  simp only [h3, ↓reduceDIte]
  by_cases h4 : k < 654
  · simp only [h4, ↓reduceIte]; exact pow_mem (S := unitInterval.submonoid) h1mr _
  simp only [h4, ↓reduceIte]
  by_cases h5 : k < 691
  · simp only [h5, ↓reduceIte]; exact pow_mem (S := unitInterval.submonoid) h1mr _
  simp only [h5, ↓reduceIte]
  by_cases h6 : k = 691
  · simp only [h6, ↓reduceIte]; exact unitInterval.mul_mem (unitInterval.mul_mem htg (pow_mem (S :=
      unitInterval.submonoid) ha _)) (pow_mem (S := unitInterval.submonoid) h1mr _)
  simp only [h6, ↓reduceIte]
  by_cases h7 : k = 692
  · simp only [h7, ↓reduceIte]; exact unitInterval.mul_mem (unitInterval.mul_mem htg (pow_mem (S :=
      unitInterval.submonoid) ha _)) (pow_mem (S := unitInterval.submonoid) h1mr _)
  · simp only [h7, ↓reduceIte]
    have hr1 : ((exactA g H s x) ^ 2) ^ g * (exactA g H s x) ^ aTargetExp ⟨5, by omega⟩ *
        (1 - (exactA g H s x) ^ 2000) ^ 4950 ∈ Set.Icc (0 : ℝ) 1 :=
      unitInterval.mul_mem (unitInterval.mul_mem htg (pow_mem (S := unitInterval.submonoid) ha _))
        (pow_mem (S := unitInterval.submonoid) h1mr _)
    have hr3 : ((exactA g H s x) ^ 2) ^ g * (exactA g H s x) ^ aTargetExp ⟨6, by omega⟩ *
        (1 - (exactA g H s x) ^ 2000) ^ 4950 ∈ Set.Icc (0 : ℝ) 1 :=
      unitInterval.mul_mem (unitInterval.mul_mem htg (pow_mem (S := unitInterval.submonoid) ha _))
        (pow_mem (S := unitInterval.submonoid) h1mr _)
    split_ifs
    · exact unitInterval.mul_mem hr3 (pow_mem (S := unitInterval.submonoid) h1mt 16)
    · exact unitInterval.mul_mem hr1 (pow_mem (S := unitInterval.submonoid) h1mt 12)
    · exact unitInterval.mul_mem hr1 (pow_mem (S := unitInterval.submonoid) h1mt 6)
    · exact unitInterval.mul_mem hr3 (pow_mem (S := unitInterval.submonoid) h1mt 6)
    · exact unitInterval.mul_mem (unitInterval.mul_mem hr3 (pow_mem (S :=
        unitInterval.submonoid) h1mt 6)) ht

private theorem exactScalarValHi_mem_Icc {g : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    exactScalarValHi g H s x k ∈ Set.Icc (0 : ℝ) 1 := by
  set a := exactA g H s x
  have ha_nn : 0 ≤ a := exactA_nonneg hH hs.1 hx.1
  have ha_sm : a ≤ 1 / 1000000 := exactA_le_small hg hH hs hx
  have ha1 : a ≤ 1 := ha_sm.trans (by norm_num)
  have hr_nn : 0 ≤ a ^ 2000 := pow_nonneg ha_nn 2000
  have hr_sm : a ^ 2000 ≤ 1 / 1000000 :=
    (pow_le_pow_of_le_one ha_nn ha1 (by omega : 1 ≤ 2000)).trans (by simpa using ha_sm)
  have hr2_nn : 0 ≤ a ^ 4000 := pow_nonneg ha_nn 4000
  have hr2_sm : a ^ 4000 ≤ 1 / 1000000 :=
    (pow_le_pow_of_le_one ha_nn ha1 (by omega : 1 ≤ 4000)).trans (by simpa using ha_sm)
  have hcr : ∀ c : ℕ, c ≤ 55 → (c : ℝ) * a ^ 2000 ∈ Set.Icc (0 : ℝ) (1 / 1000) := fun c hc =>
    ⟨mul_nonneg (Nat.cast_nonneg c) hr_nn,
     (mul_le_mul (by exact_mod_cast hc : (c : ℝ) ≤ 55) hr_sm hr_nn (by norm_num)).trans
       (by norm_num)⟩
  have hcr2 : ∀ c : ℕ, c ≤ 55 → (c : ℝ) * a ^ 4000 ∈ Set.Icc (0 : ℝ) (1 / 1000) := fun c hc =>
    ⟨mul_nonneg (Nat.cast_nonneg c) hr2_nn,
     (mul_le_mul (by exact_mod_cast hc : (c : ℝ) ≤ 55) hr2_sm hr2_nn (by norm_num)).trans
       (by norm_num)⟩
  have hfac : ∀ i : ℕ, i < 55 → 1 - ((i + 1 : ℕ) : ℝ) * a ^ 4000 ∈ Set.Icc (0 : ℝ) 1 := fun i hi =>
    let hv := hcr2 (i + 1) (by omega)
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  unfold exactScalarValHi; dsimp only
  by_cases h1 : k < 753
  · simp only [h1, ↓reduceIte]
    have hv := hcr2 (k - 698 + 1) (by omega)
    exact unitInterval.mul_mem ⟨hv.1, hv.2.trans (by norm_num)⟩ ⟨by linarith
      [hv.2], by linarith [hv.1]⟩
  simp only [h1, ↓reduceIte]
  by_cases h2 : k < 808
  · simp only [h2, ↓reduceIte]
    have hv1 := hcr (k - 753 + 1) (by omega)
    have hv2 := hcr2 (k - 753 + 1) (by omega)
    exact unitInterval.mul_mem ⟨hv1.1, hv1.2.trans (by norm_num)⟩ ⟨by linarith [hv2.2], by linarith
      [hv2.1]⟩
  simp only [h2, ↓reduceIte]
  by_cases h3 : k < 863
  · simp only [h3, ↓reduceIte]
    have hv1 := hcr (k - 808 + 1) (by omega)
    have hv2 := hcr2 (k - 808 + 1) (by omega)
    have hnum : ((k - 808 + 1 : ℕ) : ℝ) * a ^ 2000 *
        (1 - 2 * (((k - 808 + 1 : ℕ) : ℝ) * a ^ 4000)) ∈ Set.Icc (0 : ℝ) 1 :=
      unitInterval.mul_mem ⟨hv1.1, hv1.2.trans (by norm_num)⟩ ⟨by linarith [hv2.2], by linarith
        [hv2.1]⟩
    have hden : 1 ≤ 1 + ((k - 808 + 1 : ℕ) : ℝ) * a ^ 4000 *
        (1 - 2 * (((k - 808 + 1 : ℕ) : ℝ) * a ^ 4000)) := by
      have : 0 ≤ ((k - 808 + 1 : ℕ) : ℝ) * a ^ 4000 *
          (1 - 2 * (((k - 808 + 1 : ℕ) : ℝ) * a ^ 4000)) :=
        mul_nonneg hv2.1 (by linarith [hv2.2])
      linarith
    exact ⟨div_nonneg hnum.1 (by linarith), (div_le_one (by linarith)).2 (hnum.2.trans hden)⟩
  simp only [h3, ↓reduceIte]
  by_cases h4 : k < 918
  · simp only [h4, ↓reduceIte]
    exact unitInterval.prod_mem fun i hi => hfac i (by rw [mem_range] at hi; omega)
  simp only [h4, ↓reduceIte]
  by_cases h5 : k < 973
  · simp only [h5, ↓reduceDIte]
    exact unitInterval.prod_mem fun i _ => hfac i.val i.isLt
  simp only [h5, ↓reduceDIte]
  by_cases h6 : k < 2018
  · simp only [h6, ↓reduceDIte]
    set j : Fin siteMainLayers := ⟨(k - 973) / 19, by unfold siteMainLayers; omega⟩
    have hv2 := hcr2 (j.val + 1) (by have := j.isLt; unfold siteMainLayers at this; omega)
    have hcj_nn : 0 ≤ ((j.val + 1 : ℕ) : ℝ) * a ^ 4000 *
        (1 - 2 * (((j.val + 1 : ℕ) : ℝ) * a ^ 4000)) :=
      mul_nonneg hv2.1 (by linarith [hv2.2])
    have hcj_le : ((j.val + 1 : ℕ) : ℝ) * a ^ 4000 *
        (1 - 2 * (((j.val + 1 : ℕ) : ℝ) * a ^ 4000)) ≤ 1 / 1000 :=
      (mul_le_of_le_one_right hv2.1 (by linarith [hv2.1])).trans hv2.2
    have hb_pow : (1 + ((j.val + 1 : ℕ) : ℝ) * a ^ 4000 *
        (1 - 2 * (((j.val + 1 : ℕ) : ℝ) * a ^ 4000))) ^ ((k - 973) % 19) ≤ 2 := by
      calc _ ≤ (1 + 1 / 1000 : ℝ) ^ ((k - 973) % 19) :=
            pow_le_pow_left₀ (by linarith) (by linarith) _
        _ ≤ (1 + 1 / 1000 : ℝ) ^ 18 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ 2 := by norm_num
    have hp : ∏ i ∈ univ.erase j, (1 - ((i.val + 1 : ℕ) : ℝ) * a ^ 4000) ∈ Set.Icc (0 : ℝ) 1 :=
      unitInterval.prod_mem fun i _ => hfac i.val i.isLt
    refine ⟨div_nonneg (mul_nonneg hp.1 (pow_nonneg (by linarith) _)) zero_le_two, ?_⟩
    rw [div_le_one zero_lt_two]
    exact (mul_le_mul hp.2 hb_pow (pow_nonneg (by linarith) _) zero_le_one).trans (by norm_num)
  · simp only [h6, ↓reduceDIte]; exact ⟨le_rfl, zero_le_one⟩

/-- Every exact scalar is a valid probability for admissible inputs. -/
theorem exactScalarVal_mem_Icc {g : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {s x : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    exactScalarVal g H s x k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold exactScalarVal
  split_ifs
  · exact exactScalarValLo_mem_Icc hH hs hx k
  · exact exactScalarValMid_mem_Icc hg hH hs hx k
  · exact exactScalarValHi_mem_Icc hg hH hs hx k

/-! ### Lower bound `≥ 1 / 2` on every gate LHS -/

private theorem fixedGateSpec_fst_eq_const_one {k : Fin siteMainNumGates} (h808 : k.val + 2 < 808) :
    (fixedGateSpec k).1 = PolyList.const 1 := by
  unfold fixedGateSpec; dsimp only
  by_cases c1 : k.val + 2 < 26; · simp only [c1, ↓reduceIte]; split_ifs <;> rfl
  simp only [c1, ↓reduceIte]; by_cases c2 : k.val + 2 = 26; · simp [c2]
  simp only [c2, ↓reduceIte]; by_cases c3 : k.val + 2 = 27; · simp [c3]
  simp only [c3, ↓reduceIte]; by_cases c4 : k.val + 2 = 28; · simp [c4]
  simp only [c4, ↓reduceIte]; by_cases c5 : k.val + 2 < 45; · simp [c5]
  simp only [c5, ↓reduceIte]; by_cases c6 : k.val + 2 < 72; · simp [c6]
  simp only [c6, ↓reduceIte]; by_cases c7 : k.val + 2 = 72; · simp [c7]
  simp only [c7, ↓reduceIte]
  by_cases c8 : k.val + 2 < 465; · simp only [c8, ↓reduceDIte]; split_ifs <;> rfl
  simp only [c8, ↓reduceDIte]; by_cases c9 : k.val + 2 < 473; · simp [c9]
  simp only [c9, ↓reduceIte]; by_cases c10 : k.val + 2 = 473; · simp [c10]
  simp only [c10, ↓reduceIte]
  by_cases c11 : k.val + 2 < 511; · simp only [c11, ↓reduceIte]; split_ifs <;> rfl
  simp only [c11, ↓reduceIte]
  by_cases c12 : k.val + 2 < 527; · simp only [c12, ↓reduceIte]; split_ifs <;> rfl
  simp only [c12, ↓reduceIte]; by_cases c13 : k.val + 2 < 530; · simp [c13]
  simp only [c13, ↓reduceIte]
  by_cases c14 : k.val + 2 < 566; · simp only [c14, ↓reduceIte]; split_ifs <;> rfl
  simp only [c14, ↓reduceIte]; by_cases c15 : k.val + 2 < 578; · simp [c15]
  simp only [c15, ↓reduceIte]
  by_cases c16 : k.val + 2 < 617; · simp only [c16, ↓reduceDIte]; split_ifs <;> rfl
  simp only [c16, ↓reduceDIte]
  by_cases c17 : k.val + 2 < 654; · simp only [c17, ↓reduceIte]; split_ifs <;> rfl
  simp only [c17, ↓reduceIte]
  by_cases c18 : k.val + 2 < 691; · simp only [c18, ↓reduceIte]; split_ifs <;> rfl
  simp only [c18, ↓reduceIte]; by_cases c19 : k.val + 2 = 691; · simp [c19]
  simp only [c19, ↓reduceIte]; by_cases c20 : k.val + 2 = 692; · simp [c20]
  simp only [c20, ↓reduceIte]
  by_cases c21 : k.val + 2 < 698; · simp only [c21, ↓reduceIte]; split_ifs <;> rfl
  simp only [c21, ↓reduceIte]; by_cases c22 : k.val + 2 < 753; · simp only [c22, ↓reduceIte]
  simp only [c22, ↓reduceIte, h808]

/-- The coefficient of the new scalar in every gate is at least one half. -/
theorem exactScalarEnv_gate_lhs_ge {g : ℕ} (hg : 1 ≤ g) {H : ℤ} (hH : 1 ≤ H)
    {base : ℕ × ℕ → ℝ} (hs : base (scalarVar idxS) ∈ Set.Icc (0 : ℝ) 1)
    (hx : base (scalarVar idxX) ∈ Set.Icc (0 : ℝ) 1) (k : Fin siteMainNumGates) :
    (1 / 2 : ℝ) ≤ (gateSpec g H k).1.eval (exactScalarEnv g H base) := by
  have hk := k.isLt; unfold siteMainNumGates at hk
  set s := base (scalarVar idxS); set x := base (scalarVar idxX)
  set a := exactA g H s x
  have ha_nn : 0 ≤ a := exactA_nonneg hH hs.1 hx.1
  have ha_sm : a ≤ 1 / 1000000 := exactA_le_small hg hH hs hx
  have hr2_sm : a ^ 4000 ≤ 1 / 1000000 :=
    (pow_le_pow_of_le_one ha_nn (ha_sm.trans (by norm_num)) (by omega : 1 ≤ 4000)).trans
      (by simpa using ha_sm)
  unfold gateSpec
  by_cases h0 : k.val = 0
  · rw [ite_eq_left h0]; simp only [eval_const, Int.cast_mul, Int.cast_ofNat]
    have hH' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  rw [ite_eq_right h0]
  by_cases h1 : k.val = 1
  · rw [ite_eq_left h1]; simp only [eval_const]; norm_num
  rw [ite_eq_right h1]
  by_cases h26 : k.val = 26
  · rw [ite_eq_left h26]; simp only [eval_const]; norm_num
  rw [ite_eq_right h26]
  by_cases h808 : k.val + 2 < 808
  · rw [fixedGateSpec_fst_eq_const_one h808]; simp only [eval_const]; norm_num
  unfold fixedGateSpec; dsimp only
  simp only [show ¬(k.val + 2 < 26) by omega, show k.val + 2 ≠ 26 by omega,
    show k.val + 2 ≠ 27 by omega, show k.val + 2 ≠ 28 by omega, show ¬(k.val + 2 < 45) by omega,
    show ¬(k.val + 2 < 72) by omega, show k.val + 2 ≠ 72 by omega, show ¬(k.val + 2 < 465) by omega,
    show ¬(k.val + 2 < 473) by omega, show k.val + 2 ≠ 473 by omega,
    show ¬(k.val + 2 < 511) by omega, show ¬(k.val + 2 < 527) by omega,
    show ¬(k.val + 2 < 530) by omega, show ¬(k.val + 2 < 566) by omega,
    show ¬(k.val + 2 < 578) by omega, show ¬(k.val + 2 < 617) by omega,
    show ¬(k.val + 2 < 654) by omega, show ¬(k.val + 2 < 691) by omega,
    show k.val + 2 ≠ 691 by omega, show k.val + 2 ≠ 692 by omega, show ¬(k.val + 2 < 698) by omega,
    show ¬(k.val + 2 < 753) by omega, h808, ↓reduceIte, ↓reduceDIte]
  by_cases h863 : k.val + 2 < 863
  · simp only [h863, ↓reduceIte, eval_append, eval_const, eval_sVar, Int.cast_one]
    have hmem := exactScalarVal_mem_Icc hg hH hs hx (idxLayerC (k.val + 2 - 808))
    rw [exactScalarEnv_scalarVar g H base (by unfold idxLayerC siteMainUsedScalars; omega)]
    linarith [hmem.1]
  simp only [h863, ↓reduceIte]
  by_cases h918 : k.val + 2 < 918
  · simp only [h918, ↓reduceIte]; split_ifs <;> norm_num
  simp only [h918, ↓reduceIte]
  by_cases h973 : k.val + 2 < 973
  · simp only [h973, ↓reduceIte, eval_sub, eval_const, eval_smul, eval_sVar, Int.cast_one,
      Int.cast_natCast]
    rw [exactScalarEnv_scalarVar g H base
      (by unfold idxRSq idxAExp idxAExpStep siteMainUsedScalars; omega), exactScalarVal_idxRSq]
    have hj : ((k.val + 2 - 918 + 1 : ℕ) : ℝ) ≤ 55 := by
      exact_mod_cast (by omega : k.val + 2 - 918 + 1 ≤ 55)
    have hmul : ((k.val + 2 - 918 + 1 : ℕ) : ℝ) * a ^ 4000 ≤ 55 / 1000000 :=
      (mul_le_mul hj hr2_sm (pow_nonneg ha_nn 4000) (by norm_num)).trans (by norm_num)
    linarith
  · simp only [h973, ↓reduceIte]; split_ifs <;> norm_num

end Percolation.SiteMain
