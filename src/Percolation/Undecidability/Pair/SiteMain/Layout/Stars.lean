/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteMain.Layout.CutAssignments

/-!
# The star and core monitor layouts on finite terminals

See `GUIDE.md` §10, the site pair reduction.
-/

@[expose] public section

open Finset
open Percolation.SiteRuler Percolation.SiteStars

namespace Percolation.SiteMain

/-! ### Instantiating `StarData` on `Fin n` (`276000 ≤ n`) -/

/-- Interpolation parameter `v_j = (j + 1) * r ^ 2` for layer `j : Fin 55`. -/
def layerV (r : ℝ) (j : Fin siteMainLayers) : ℝ :=
  ((j.val + 1 : ℕ) : ℝ) * r ^ 2

/-- Denominator `b_j = 1 + v_j (1 - 2 v_j)` for layer `j : Fin 55`. -/
def layerB (r : ℝ) (j : Fin siteMainLayers) : ℝ :=
  1 + layerV r j * (1 - 2 * layerV r j)

/-- Second half-rate `y` of arm `(layer, x, k)` at scale `r = a ^ 2000`. -/
noncomputable def armRateY (r : ℝ) (layer : Fin siteMainLayers) (k : ArmKind) : ℝ :=
  if k.isOptional then
    ((layer.val + 1 : ℕ) : ℝ) * r * (1 - 2 * layerV r layer) / layerB r layer
  else
    ((layer.val + 1 : ℕ) : ℝ) * r

/-- Arms disabled by tag `t : Fin 56981` on root side `side : Bool` (`false` = left/red,
`true` = right/blue): `t = 0` disables all arms on `side`; `t = tagIdx id layer` disables all
arms on `side` EXCEPT those in `layer` used by `assignRole id`. -/
def disabledArms (side : Bool) (t : Fin siteMainTagsPerSide) : Finset (Fin siteMainArms) :=
  match decodeTagIdx t with
  | none => univ.filter fun idx => (decodeArm idx).2.2.side = side
  | some (layer, aFin) =>
      let role := assignRole (finToAssign aFin)
      univ.filter fun idx =>
        let (l, x, k) := decodeArm idx
        k.side = side ∧ ¬(l = layer ∧ armUsedByRole (role x) k = true)

/-- The concrete two-star probe layout `StarData 4950 56981 56981 (Fin n)` inside `Fin n`
for any `n` with `siteMainOverhead ≤ n` and scale `r`. -/
noncomputable def siteMainStarData (n : ℕ) (hn : siteMainOverhead ≤ n) (r : ℝ) :
    StarData siteMainArms siteMainTagsPerSide siteMainTagsPerSide (Fin n) where
  V := univ.filter fun v : Fin n => v.val < 36
  arm := fun idx =>
    let (layer, x, k) := decodeArm idx
    { side := k.side
      endpt := ⟨armEndptIdx x k, (armEndptIdx_lt_36 x k).trans_le
        (by unfold siteMainOverhead at hn; omega)⟩
      rateX := r
      rateY := armRateY r layer k }
  arm_endpt_mem := fun idx => by
    simp only [mem_filter, mem_univ, true_and]
    exact armEndptIdx_lt_36 _ _
  setL := disabledArms false
  setR := disabledArms true
  setL_side := fun a j hj => by
    unfold disabledArms at hj
    cases h : decodeTagIdx a <;> rw [h] at hj <;> simp only [mem_filter, mem_univ, true_and] at hj
    · exact hj
    · exact hj.1
  setR_side := fun b j hj => by
    unfold disabledArms at hj
    cases h : decodeTagIdx b <;> rw [h] at hj <;> simp only [mem_filter, mem_univ, true_and] at hj
    · exact hj
    · exact hj.1
  fullL := fullTagIdx
  fullR := fullTagIdx
  setL_fullL := by simp [disabledArms, decodeTagIdx, fullTagIdx]
  setR_fullR := by simp [disabledArms, decodeTagIdx, fullTagIdx]
  loc := fun s => ⟨starSlotIdx s, (starSlotIdx_lt_scalarBase s).trans_le
    (by have := scalarBase_add_leaves_lt_overhead; omega)⟩
  loc_injective := fun s₁ s₂ h => starSlotIdx_injective (congrArg Fin.val h)
  loc_notMem_V := fun s hm => by
    simp only [mem_filter, mem_univ, true_and] at hm
    have := siteMainCoreCount_le_starSlotIdx s
    unfold siteMainCoreCount at this; omega

/-- Core 18-port `PortMonitorData 18 (Fin n)` with optional single output terminal `outIdx`. -/
def siteMainCoreData (n : ℕ) (hn : siteMainOverhead ≤ n) (outOpt : Option (Fin n))
    (hout : ∀ o, outOpt = some o → siteMainCoreCount ≤ o.val) :
    PortMonitorData 18 (Fin n) where
  B := fun i => ⟨coreB (port18Equiv.symm i), by
    have := coreB_lt (port18Equiv.symm i); unfold siteMainOverhead at hn; omega⟩
  A := fun i => ⟨coreA (port18Equiv.symm i), by
    have := coreA_lt (port18Equiv.symm i); unfold siteMainOverhead at hn; omega⟩
  C := fun i => ⟨coreC (port18Equiv.symm i), by
    have := coreC_lt (port18Equiv.symm i); unfold siteMainOverhead at hn; omega⟩
  L := match outOpt with | none => ∅ | some o => {o}
  z := fun i => ⟨coreZ (port18Equiv.symm i), by
    have := coreZ_lt (port18Equiv.symm i); unfold siteMainOverhead at hn; omega⟩
  U := ⟨coreU, by unfold coreU siteMainOverhead at *; omega⟩
  w := ⟨coreW, by unfold coreW siteMainOverhead at *; omega⟩
  injective_B := fun i j h => by
    have := congrArg Fin.val h
    simp only [coreB, Equiv.apply_symm_apply] at this
    exact Fin.ext this
  injective_A := fun i j h => by
    have := congrArg Fin.val h; simp only [coreA, Equiv.apply_symm_apply] at this
    exact Fin.ext (by omega)
  injective_C := fun i j h => by
    have := congrArg Fin.val h; simp only [coreC, Equiv.apply_symm_apply] at this
    exact Fin.ext (by omega)
  injective_z := fun i j h => by
    have := congrArg Fin.val h; simp only [coreZ, Equiv.apply_symm_apply] at this
    exact Fin.ext (by omega)
  disjoint_BA := fun i j h => by
    have := congrArg Fin.val h; have hi := i.isLt
    simp only [coreB, coreA, Equiv.apply_symm_apply] at this; omega
  disjoint_BC := fun i j h => by
    have := congrArg Fin.val h; have hi := i.isLt
    simp only [coreB, coreC, Equiv.apply_symm_apply] at this; omega
  disjoint_AC := fun i j h => by
    have := congrArg Fin.val h; have hi := i.isLt
    simp only [coreA, coreC, Equiv.apply_symm_apply] at this; omega
  notMem_L_B := fun i hm => by
    cases outOpt with
    | none => exact notMem_empty _ hm
    | some o =>
      simp only [mem_singleton] at hm
      have h1 : coreB (port18Equiv.symm i) = o.val := congrArg Fin.val hm
      have h2 := hout o rfl; have h3 := coreB_lt (port18Equiv.symm i)
      unfold siteMainCoreCount at h2; omega
  disjoint_zB := fun i j h => by
    have := congrArg Fin.val h; have hj := j.isLt
    simp only [coreZ, coreB, Equiv.apply_symm_apply] at this; omega
  disjoint_zA := fun i j h => by
    have := congrArg Fin.val h; have hj := j.isLt
    simp only [coreZ, coreA, Equiv.apply_symm_apply] at this; omega
  disjoint_zC := fun i j h => by
    have := congrArg Fin.val h; have hj := j.isLt
    simp only [coreZ, coreC, Equiv.apply_symm_apply] at this; omega
  notMem_L_z := fun i hm => by
    cases outOpt with
    | none => exact notMem_empty _ hm
    | some o =>
      simp only [mem_singleton] at hm
      have h1 : coreZ (port18Equiv.symm i) = o.val := congrArg Fin.val hm
      have h2 := hout o rfl; have h3 := coreZ_lt (port18Equiv.symm i)
      unfold siteMainCoreCount at h2; omega
  ne_zU := fun i h => by
    have := congrArg Fin.val h; have hi := i.isLt
    simp only [coreZ, coreU, Equiv.apply_symm_apply] at this; omega
  ne_zw := fun i h => by
    have := congrArg Fin.val h; have hi := i.isLt
    simp only [coreZ, coreW, Equiv.apply_symm_apply] at this; omega
  ne_UB := fun i h => by
    have := congrArg Fin.val h; have hi := i.isLt
    simp only [coreU, coreB, Equiv.apply_symm_apply] at this; omega
  ne_UA := fun i h => by
    have := congrArg Fin.val h; have hi := i.isLt
    simp only [coreU, coreA, Equiv.apply_symm_apply] at this; omega
  ne_UC := fun i h => by
    have := congrArg Fin.val h; have hi := i.isLt
    simp only [coreU, coreC, Equiv.apply_symm_apply] at this; omega
  notMem_L_U := fun hm => by
    cases outOpt with
    | none => exact notMem_empty _ hm
    | some o =>
      simp only [mem_singleton] at hm
      have h1 := congrArg Fin.val hm; have h2 := hout o rfl
      dsimp only [coreU, siteMainCoreCount] at h1 h2; omega
  ne_wB := fun i h => by
    have := congrArg Fin.val h; have hi := i.isLt
    simp only [coreW, coreB, Equiv.apply_symm_apply] at this; omega
  ne_wA := fun i h => by
    have := congrArg Fin.val h; have hi := i.isLt
    simp only [coreW, coreA, Equiv.apply_symm_apply] at this; omega
  ne_wC := fun i h => by
    have := congrArg Fin.val h; have hi := i.isLt
    simp only [coreW, coreC, Equiv.apply_symm_apply] at this; omega
  notMem_L_w := fun hm => by
    cases outOpt with
    | none => exact notMem_empty _ hm
    | some o =>
      simp only [mem_singleton] at hm
      have h1 := congrArg Fin.val hm; have h2 := hout o rfl
      dsimp only [coreW, siteMainCoreCount] at h1 h2; omega
  ne_Uw := fun h => by
    have := congrArg Fin.val h; dsimp only [coreU, coreW] at this; omega

/-! ### Two-star parameter budget and `StarPairTests` extraction -/

private lemma starRate_le {a s : ℝ} (hp : RulerParams a s) :
    a ^ 2000 ≤ ((1000000 : ℝ) * (siteMainStarN : ℝ) ^ 4)⁻¹ := by
  have hN : (siteMainStarN : ℝ) ≤ (1000000 : ℝ) ^ 2 := by
    unfold siteMainStarN
    rw [Nat.cast_pow, show (20 : ℕ) = 10 * 2 by rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  calc
    a ^ 2000 ≤ a ^ 9 := a_pow_le_pow hp (by omega)
    _ ≤ (1000000 : ℝ)⁻¹ ^ 9 := pow_le_pow_left₀ hp.a_pos.le (a_le_inv_million hp) _
    _ ≤ _ := by
      rw [inv_pow, inv_le_inv₀ (by positivity) (by unfold siteMainStarN; positivity),
        show (9 : ℕ) = 2 * 4 + 1 by rfl, pow_succ' (1000000 : ℝ), pow_mul (1000000 : ℝ) 2 4]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 4) (by norm_num)

-- The optional correction factor is at most one and at least `r`.
private lemma optionalRate_mem {r x v : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4) (hx : r ≤ x)
    (hv : 0 ≤ v) (hv' : v ≤ 1 / 4) :
    x * (1 - 2 * v) / (1 + v * (1 - 2 * v)) ∈ Set.Icc (r ^ 2) x := by
  have hf : r * 2 ≤ 1 - 2 * v := by linarith only [hr', hv']
  have hf₀ := (mul_nonneg hr zero_le_two).trans hf
  have hf₁ : 1 - 2 * v ≤ 1 := sub_le_self _ (mul_nonneg zero_le_two hv)
  have hb₁ : 1 ≤ 1 + v * (1 - 2 * v) := le_add_of_nonneg_right (mul_nonneg hv hf₀)
  have hb₂ : 1 + v * (1 - 2 * v) ≤ 2 := calc
    _ ≤ 1 + v := add_le_add le_rfl (mul_le_of_le_one_right hv hf₁)
    _ ≤ 2 := (add_le_add le_rfl hv').trans (by norm_num)
  refine ⟨(le_div_iff₀ (zero_lt_one.trans_le hb₁)).2 ?_, ?_⟩
  · calc
      _ ≤ r ^ 2 * 2 := mul_le_mul_of_nonneg_left hb₂ (sq_nonneg r)
      _ = r * (r * 2) := by rw [sq, mul_assoc]
      _ ≤ x * (1 - 2 * v) := mul_le_mul hx hf (mul_nonneg hr zero_le_two) (hr.trans hx)
  · exact (div_le_self (mul_nonneg (hr.trans hx) hf₀) hb₁).trans
      (mul_le_of_le_one_right (hr.trans hx) hf₁)

private lemma armRates_mem {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ (1000000 : ℝ)⁻¹)
    (layer : Fin siteMainLayers) (k : ArmKind) :
    r ∈ Set.Icc (r ^ 2) (siteMainStarN * r) ∧
      armRateY r layer k ∈ Set.Icc (r ^ 2) (siteMainStarN * r) := by
  have hc : (1 : ℝ) ≤ ((layer.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hc55 : ((layer.val + 1 : ℕ) : ℝ) ≤ 55 := by
    exact_mod_cast (show layer.val + 1 ≤ 55 from layer.isLt)
  have h55N : (55 : ℝ) ≤ siteMainStarN := by
    exact_mod_cast (show 55 ≤ siteMainStarN by unfold siteMainStarN; omega)
  have hx := le_mul_of_one_le_left hr hc
  have hN := mul_le_mul_of_nonneg_right (hc55.trans h55N) hr
  have hr₂ : r ^ 2 ≤ r := by
    rw [sq]
    exact mul_le_of_le_one_right hr (hr'.trans (by norm_num))
  refine ⟨⟨hr₂, hx.trans hN⟩, ?_⟩
  unfold armRateY
  split
  · have hv : 0 ≤ layerV r layer := mul_nonneg (zero_le_one.trans hc) (sq_nonneg r)
    have hv' : layerV r layer ≤ 1 / 4 :=
      (mul_le_mul hc55 (hr₂.trans hr') (sq_nonneg r) (by norm_num)).trans (by norm_num)
    have h := optionalRate_mem hr (hr'.trans (by norm_num)) hx hv hv'
    exact ⟨h.1, h.2.trans hN⟩
  · exact ⟨hr₂.trans hx, hN⟩

/-- `siteMainStarData` satisfies `StarParams` at `N = siteMainStarN`, `r = a ^ 2000`,
`ε = a ^ 400000`. -/
theorem starParams_siteMainStarData {n : ℕ} (hn : siteMainOverhead ≤ n) {a s : ℝ}
    (hp : RulerParams a s) :
    (siteMainStarData n hn (a ^ 2000)).StarParams siteMainStarN (a ^ 2000) (a ^ 400000) := by
  have hr_pos : 0 < a ^ 2000 := pow_pos hp.a_pos 2000
  have hV_card : (siteMainStarData n hn (a ^ 2000)).V.card ≤ 36 := by
    unfold siteMainStarData
    calc (univ.filter fun i : Fin n => i.val < 36).card
        ≤ (range 36).card := by
          refine Finset.card_le_card_of_injOn Fin.val
            (fun i hi => mem_range.2 (mem_filter.1 hi).2) (fun _ _ _ _ h => Fin.ext h)
      _ = 36 := card_range 36
  refine ⟨by unfold siteMainArms; omega, ?_, hr_pos, starRate_le hp, ?_, pow_pos hp.a_pos _, ?_⟩
  · unfold siteMainStarN siteMainArms siteMainTagsPerSide siteMainLayers siteMainAssigns
    omega
  · intro j
    exact armRates_mem hr_pos.le (a_pow_le_inv_million hp (by omega))
      (decodeArm j).1 (decodeArm j).2.2
  · rw [← pow_mul]
    exact a_pow_le_pow hp (by omega)

end Percolation.SiteMain
