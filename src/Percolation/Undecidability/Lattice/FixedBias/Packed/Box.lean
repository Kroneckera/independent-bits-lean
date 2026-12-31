/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.Reading

/-!
# Rigidity of the auxiliary box

For a deficient frame the readings determine two coordinates of each auxiliary mark.
Strict decrease in the other coordinates then fixes both marks exactly.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- Strict maximality of `s • L (e_0 + e_1)` among sites with coordinates `0` and `1` equal to
`s * L`. -/
private lemma box_site_strict_max (hd : 2 ≤ d) (E : KernelExpansion d K) {L : ℕ}
    (hmono : 640 * E.scale ^ 3 * (d + 20 * E.scale) ≤ (L : ℝ))
    {s : ℤ} (hs : s = 1 ∨ s = -1) {z : Site d}
    (hz0' : z (axis₀ hd) = s * L) (hz1' : z (axis₁ hd) = s * L)
    (hne : z ≠ s • (L • step (axis₀ hd) + L • step (axis₁ hd))) :
    K z < K (L • step (axis₀ hd) + L • step (axis₁ hd)) := by
  set B0 : Site d := L • step (axis₀ hd) + L • step (axis₁ hd)
  set Bs : Site d := s • B0
  have hKBs : K Bs = K B0 := by
    rcases hs with rfl | rfl
    · simp [Bs]
    · simp [Bs, E.kernel_neg]
  have hs_abs : s.natAbs = 1 := by rcases hs with rfl | rfl <;> rfl
  suffices h : ∀ M : ℕ, ∀ w : Site d, w (axis₀ hd) = s * L → w (axis₁ hd) = s * L →
      (∑ j : Fin d, if 2 ≤ j.val then (w j).natAbs else 0) = M →
      (M = 0 → w = Bs) ∧ (0 < M → K w < K B0) by
    have := h _ z hz0' hz1' rfl
    exact this.2 (Nat.pos_of_ne_zero fun h0 => hne (this.1 h0))
  intro M
  induction M with
  | zero =>
    intro w hw0 hw1 hsum
    refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 0)⟩
    ext j
    by_cases h0 : j.val = 0
    · have hj : j = (axis₀ hd) := Fin.ext h0
      rw [hj]; simp [Bs, B0, hw0, step_of_ne]
    · by_cases h1 : j.val = 1
      · have hj : j = (axis₁ hd) := Fin.ext h1
        rw [hj]; simp [Bs, B0, hw1, step_of_ne]
      · have hj2 : 2 ≤ j.val := by omega
        have hterm := Finset.sum_eq_zero_iff.1 hsum j (Finset.mem_univ j)
        simp only [hj2, ↓reduceIte, Int.natAbs_eq_zero] at hterm
        have hj0 : j ≠ (axis₀ hd) := fun h => h0 (congrArg Fin.val h)
        have hj1 : j ≠ (axis₁ hd) := fun h => h1 (congrArg Fin.val h)
        simp [Bs, B0, hterm, step_of_ne hj0, step_of_ne hj1]
  | succ M ih =>
    intro w hw0 hw1 hsum
    refine ⟨fun h => absurd h (Nat.succ_ne_zero M), fun _ => ?_⟩
    have hex : ∃ k : Fin d, 2 ≤ k.val ∧ w k ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (∑ j : Fin d, if 2 ≤ j.val then (w j).natAbs else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          split_ifs with hj
          · simp [hall j hj]
          · rfl
      omega
    obtain ⟨k, hk2, hwk⟩ := hex
    let σ : ℤ := if 0 < w k then 1 else -1
    let w' : Site d := w - σ • step k
    have hw_eq : w = w' + σ • step k := by simp [w']
    have hk0 : k ≠ (axis₀ hd) := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hk1 : k ≠ (axis₁ hd) := fun h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hw'0 : w' (axis₀ hd) = s * L := by simp [w', hw0, step_of_ne hk0.symm]
    have hw'1 : w' (axis₁ hd) = s * L := by simp [w', hw1, step_of_ne hk1.symm]
    have hsup' : L ≤ supNorm w' := by
      calc L = (s * (L : ℤ)).natAbs := by rw [Int.natAbs_mul, hs_abs, one_mul, Int.natAbs_natCast]
        _ = (w' (axis₀ hd)).natAbs := by rw [hw'0]
        _ ≤ supNorm w' := natAbs_le_supNorm w' (axis₀ hd)
    have hlt : K w < K w' := by
      have hbound := hmono.trans (Nat.cast_le.2 hsup')
      rw [hw_eq]
      by_cases hp : 0 < w k
      · have hσ : σ = 1 := ite_eq_left hp
        rw [hσ, one_smul]
        simpa only [one_smul] using E.kernel_add_step_lt hd (ε := 1) (k := k) hbound
          (by simp [w', hσ]; omega)
      · have hσ : σ = -1 := ite_eq_right hp
        rw [hσ, neg_smul, one_smul]
        simpa only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] using
          E.kernel_add_step_lt hd (ε := -1) (k := k) hbound
          (by simp [w', hσ]; omega)
    have hsum' : (∑ j : Fin d, if 2 ≤ j.val then (w' j).natAbs else 0) = M := by
      have hdiff : (∑ j : Fin d, if 2 ≤ j.val then (w j).natAbs else 0) =
          (∑ j : Fin d, if 2 ≤ j.val then (w' j).natAbs else 0) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have herase : (∑ j ∈ Finset.univ.erase k, if 2 ≤ j.val then (w j).natAbs else 0) =
            ∑ j ∈ Finset.univ.erase k, if 2 ≤ j.val then (w' j).natAbs else 0 :=
          Finset.sum_congr rfl fun j hj => by
            have hjk : j ≠ k := (Finset.mem_erase.1 hj).1
            simp [w', step_of_ne hjk]
        rw [herase]
        simp only [hk2, ↓reduceIte]
        have hwk_abs : (w k).natAbs = (w' k).natAbs + 1 := by
          dsimp only [w', σ]; split_ifs with hp <;>
            (simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, step_self, mul_one]; omega)
        omega
      omega
    have hle_B0 : K w' ≤ K B0 := by
      by_cases hM0 : M = 0
      · rw [(ih w' hw'0 hw'1 hsum').1 hM0, hKBs]
      · exact ((ih w' hw'0 hw'1 hsum').2 (Nat.pos_of_ne_zero hM0)).le
    exact hlt.trans_le hle_B0

/-- Rigidity of the auxiliary box sites `B_± = ± L (e_0 + e_1)` when `r = 2 < d`. -/
theorem box_site_rigidity (hd : 2 ≤ d) (E : KernelExpansion d K)
    {L : ℕ}
    (hmono : 640 * E.scale ^ 3 * (d + 20 * E.scale) ≤ (L : ℝ))
    {s : ℤ} (hs : s = 1 ∨ s = -1)
    {Y0 Y1 B : ℕ → Site d} {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop)
    (hY0 : Tendsto (fun n => (t n)⁻¹ • (fun a => (Y0 n a : ℝ))) atTop
      (𝓝 (Pi.single (axis₀ hd) 1)))
    (hY1 : Tendsto (fun n => (t n)⁻¹ • (fun a => (Y1 n a : ℝ))) atTop
      (𝓝 (Pi.single (axis₁ hd) 1)))
    (hY1_0 : ∀ᶠ n in atTop, Y1 n (axis₀ hd) = 0)
    (hY0_1 : ∀ᶠ n in atTop, Y0 n (axis₁ hd) = 0)
    (hKB : Tendsto (fun n => K (B n)) atTop
      (𝓝 (K (L • step (axis₀ hd) + L • step (axis₁ hd)))))
    (hz0 : Tendsto (fun n => (1 / 2 : ℝ) * (1 -
        (1 - K (Y1 n - B n + step (axis₀ hd)) / K (Y1 n - B n)) /
          (1 - K (Y1 n + step (axis₀ hd)) / K (Y1 n)))) atTop (𝓝 ((s * L : ℤ) : ℝ)))
    (hz1 : Tendsto (fun n => (1 / 2 : ℝ) * (1 -
        (1 - K (Y0 n - B n + step (axis₁ hd)) / K (Y0 n - B n)) /
          (1 - K (Y0 n + step (axis₁ hd)) / K (Y0 n)))) atTop (𝓝 ((s * L : ℤ) : ℝ))) :
    ∀ᶠ n in atTop, B n = s • (L • step (axis₀ hd) + L • step (axis₁ hd)) := by
  set B0 : Site d := L • step (axis₀ hd) + L • step (axis₁ hd)
  set Bs : Site d := s • B0
  -- Uniform bound `supNorm (B n) ≤ R`
  have hlam : 0 < E.norm (Pi.single (axis₀ hd) 1) := E.norm_single_pos (axis₀ hd)
  have hdc : 0 < E.decayConst := E.decayConst_pos
  obtain ⟨R, hR⟩ := exists_nat_gt
    (-Real.log (K B0 / (2 * E.decayConst)) / E.norm (Pi.single (axis₀ hd) 1))
  have hB_bdd : ∀ᶠ n in atTop, supNorm (B n) ≤ R := by
    filter_upwards [hKB.eventually (lt_mem_nhds (half_lt_self (E.pos B0)))] with n hKn
    have hle1 : K (B n) ≤ E.decayConst * Real.exp (-E.norm (fun a => (B n a : ℝ))) :=
      E.le_exp_neg_norm (B n)
    have hle1' : K B0 / (2 * E.decayConst) < Real.exp (-E.norm (fun a => (B n a : ℝ))) := by
      rw [div_lt_iff₀ (by positivity)]; linarith [hKn.trans_le hle1]
    have hle2 : E.norm (Pi.single (axis₀ hd) 1) * (supNorm (B n) : ℝ) ≤
        E.norm (fun a => (B n a : ℝ)) := by
      simpa only [norm_intCast] using
        E.mul_norm_le_norm (axis₀ hd) (fun a => (B n a : ℝ))
    have hlog := Real.log_lt_log (div_pos (E.pos B0) (by positivity)) hle1'
    rw [Real.log_exp] at hlog
    have : (supNorm (B n) : ℝ) < R := by
      have h1 : (supNorm (B n) : ℝ) <
          -Real.log (K B0 / (2 * E.decayConst)) / E.norm (Pi.single (axis₀ hd) 1) :=
        (lt_div_iff₀ hlam).2 (by linarith)
      linarith
    exact_mod_cast this.le
  -- `B n 0 = s * L` and `B n 1 = s * L` eventually
  have hB01 : ∀ᶠ n in atTop,
      B n (axis₀ hd) = s * L ∧ B n (axis₁ hd) = s * L := by
    have hT0 : Tendsto (fun n => 240 * E.scale ^ 3 * (1 + (R : ℝ)) ^ 2 / t n) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp ht).const_mul (240 * E.scale ^ 3 * (1 + (R : ℝ)) ^ 2)
      rw [mul_zero] at h
      exact h.congr fun n => by dsimp only [Function.comp_apply]; rw [← div_eq_mul_inv]
    filter_upwards [hB_bdd, hY1_0, hY0_1,
      ht.eventually_ge_atTop (max (160 * E.scale ^ 3) (32 * E.scale * (1 + (R : ℝ)))),
      hY1.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 8)),
      hY0.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 8)),
      hT0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hz0.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4)),
      hz1.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4))]
      with n hBR hy10 hy01 htn hy1b hy0b herr hz0b hz1b
    rw [dist_eq_norm] at hy1b hy0b
    rw [Real.dist_eq] at hz0b hz1b
    have hsc : 0 < E.scale := E.scale_pos
    have ht_1 : (160 * E.scale ^ 3) ≤ t n := (le_max_left _ _).trans htn
    have ht_2 : 1 + (supNorm (B n) : ℝ) ≤ t n / (32 * E.scale) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (supNorm (B n) : ℝ) ≤ R := by exact_mod_cast hBR
      have h2 : 32 * E.scale * (1 + (R : ℝ)) ≤ t n := (le_max_right _ _).trans htn
      nlinarith
    have hacc0 := (reading_accuracy_bound E (j := axis₁ hd) (k := axis₀ hd)
      hy10 ht_1 hy1b.le ht_2).2
    have hacc1 := (reading_accuracy_bound E (j := axis₀ hd) (k := axis₁ hd)
      hy01 ht_1 hy0b.le ht_2).2
    have hmonoR : 240 * E.scale ^ 3 * (1 + (supNorm (B n) : ℝ)) ^ 2 / t n ≤
        240 * E.scale ^ 3 * (1 + (R : ℝ)) ^ 2 / t n := by
      have h1 : (supNorm (B n) : ℝ) ≤ R := by exact_mod_cast hBR
      have ht_p : 0 < t n := lt_of_lt_of_le (by have := E.scale_pos; positivity) ht_1
      gcongr
    have hclose0 : |(B n (axis₀ hd) : ℝ) - ((s * L : ℤ) : ℝ)| < 1 := by
      set z0n := (1 / 2 : ℝ) * (1 - (1 - K (Y1 n - B n + step (axis₀ hd)) / K (Y1 n - B n)) /
        (1 - K (Y1 n + step (axis₀ hd)) / K (Y1 n)))
      have htri : |(B n (axis₀ hd) : ℝ) - ((s * L : ℤ) : ℝ)| ≤
          |z0n - (B n (axis₀ hd) : ℝ)| + |z0n - ((s * L : ℤ) : ℝ)| := by
        rw [abs_sub_comm z0n]
        simpa only [sub_add_sub_cancel] using
          abs_add_le ((B n (axis₀ hd) : ℝ) - z0n) (z0n - ((s * L : ℤ) : ℝ))
      linarith
    have hclose1 : |(B n (axis₁ hd) : ℝ) - ((s * L : ℤ) : ℝ)| < 1 := by
      set z1n := (1 / 2 : ℝ) * (1 - (1 - K (Y0 n - B n + step (axis₁ hd)) / K (Y0 n - B n)) /
        (1 - K (Y0 n + step (axis₁ hd)) / K (Y0 n)))
      have htri : |(B n (axis₁ hd) : ℝ) - ((s * L : ℤ) : ℝ)| ≤
          |z1n - (B n (axis₁ hd) : ℝ)| + |z1n - ((s * L : ℤ) : ℝ)| := by
        rw [abs_sub_comm z1n]
        simpa only [sub_add_sub_cancel] using
          abs_add_le ((B n (axis₁ hd) : ℝ) - z1n) (z1n - ((s * L : ℤ) : ℝ))
      linarith
    have hi0 : |B n (axis₀ hd) - s * L| < 1 := by exact_mod_cast hclose0
    have hi1 : |B n (axis₁ hd) - s * L| < 1 := by exact_mod_cast hclose1
    exact ⟨sub_eq_zero.1 (Int.abs_lt_one_iff.1 hi0), sub_eq_zero.1 (Int.abs_lt_one_iff.1 hi1)⟩
  -- Finite gap on the box `{supNorm z ≤ R}` using `box_site_strict_max`
  let S : Set (Site d) := {z : Site d | supNorm z ≤ R ∧ z (axis₀ hd) = s * L ∧
    z (axis₁ hd) = s * L ∧ z ≠ Bs}
  have hS_fin : S.Finite := by
    refine (Set.Finite.pi fun _ : Fin d => Set.finite_Icc (-(R : ℤ)) (R : ℤ)).subset ?_
    intro z hz j _
    have hnat := (natAbs_le_supNorm z j).trans hz.1
    exact ⟨by omega, by omega⟩
  by_cases hS_ne : S.Nonempty
  · obtain ⟨zmin, hzmin_f, hmax⟩ := hS_fin.toFinset.exists_max_image K
      (by rwa [Set.Finite.toFinset_nonempty])
    have hzmin : zmin ∈ S := hS_fin.mem_toFinset.1 hzmin_f
    have hgap : 0 < K B0 - K zmin :=
      sub_pos.2 (box_site_strict_max hd E hmono hs hzmin.2.1 hzmin.2.2.1 hzmin.2.2.2)
    filter_upwards [hB_bdd, hB01,
      hKB.eventually (lt_mem_nhds (show K zmin < K B0 by linarith))] with n hBR ⟨h0, h1⟩ hKgt
    by_contra hne
    have hmem : B n ∈ S := ⟨hBR, h0, h1, hne⟩
    have hle : K (B n) ≤ K zmin := hmax (B n) (hS_fin.mem_toFinset.2 hmem)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    filter_upwards [hB_bdd, hB01] with n hBR ⟨h0, h1⟩
    by_contra hne
    have hmem : B n ∈ S := ⟨hBR, h0, h1, hne⟩
    rw [hS_ne] at hmem; exact hmem

end Percolation.Lattice.Packed
