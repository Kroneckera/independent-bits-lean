/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Body.FloorRoof
public import Percolation.ThreePoint.ClosureGap.ExtremeMasses

/-!
# Laws of three terminals that no finite bond network has

The body `bondClosure (Fin 3)` contains laws that are limits of laws of bond networks but not the
law of any finite one.

* `top_eq_and_notMem_bondLaws_of_forall_le`: let `0 < ζ < 1`. Every law of the body with the largest
  mass at `⊥` among those with `ζ ≤ μ ⊤` has `μ ⊤ = ζ` and is not the law of a finite network.
* `exists_mem_bondClosure_notMem_bondLaws_top_eq`: such a law exists for every `ζ`.
* `eq_bodyRoof_of_notMem_bondLaws`: every missed law lies over the open base and on the roof.

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on the body of road
laws.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions

namespace Percolation

variable {μ : Setoid (Fin 3) → ℝ} {ζ : ℝ}

/-- Some law of the body has `ζ ≤ μ ⊤` and a positive mass at `⊥`: a star with three equal arms. -/
private theorem exists_le_top_bot_pos (hζ : ζ ∈ Set.Ioo 0 1) :
    ∃ μ ∈ bondClosure (Fin 3), ζ ≤ μ ⊤ ∧ 0 < μ ⊥ := by
  set t : ℝ := ζ ^ (1 / 3 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hζ.1 _
  have ht1 : t < 1 := Real.rpow_lt_one hζ.1.le hζ.2 (by norm_num)
  have ht3 : t ^ 3 = ζ := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hζ.1.le]
    norm_num
  refine ⟨starLaw fun _ => t, bondLaws_subset_bondClosure _ (boundedBondLaws_subset_bondLaws _ _
    (starLaw_mem_boundedBondLaws fun _ => ⟨ht0.le, ht1.le⟩)), ?_, ?_⟩
  · rw [starLaw_const, lawOver_top, ht3]
  · rw [starLaw_const, lawOver_bot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h : 1 - 3 * t ^ 2 + 2 * t ^ 3 = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    rw [h]
    exact mul_pos (pow_pos (by linarith) 2) (by linarith)

/-- **Missed laws.** Let `0 < ζ < 1`, and let `μ` have the largest mass at `⊥` among the laws of the
body with `ζ ≤ μ ⊤`. Then `μ ⊤ = ζ`, and `μ` is not the law of a finite bond network. -/
theorem top_eq_and_notMem_bondLaws_of_forall_le (hζ : ζ ∈ Set.Ioo 0 1)
    (hμ : μ ∈ bondClosure (Fin 3)) (hle : ζ ≤ μ ⊤)
    (hmax : ∀ ν ∈ bondClosure (Fin 3), ζ ≤ ν ⊤ → ν ⊥ ≤ μ ⊥) :
    μ ⊤ = ζ ∧ μ ∉ bondLaws (Fin 3) := by
  have hnn := nonneg_of_mem_bondClosure hμ
  have htop : 0 < μ ⊤ := hζ.1.trans_le hle
  have hbot : 0 < μ ⊥ := by
    obtain ⟨ν, hν, h1, h2⟩ := exists_le_top_bot_pos hζ
    exact h2.trans_le (hmax ν hν h1)
  refine ⟨hle.antisymm' (not_lt.1 fun hlt => ?_), fun h => ?_⟩
  · -- two pendant edges would separate the terminals more often
    set q := √(ζ / μ ⊤) with hq
    have hq2 : q ^ 2 = ζ / μ ⊤ := Real.sq_sqrt (div_pos hζ.1 htop).le
    have hq1 : q < 1 := (Real.sqrt_lt' one_pos).2 (by rwa [one_pow, div_lt_one htop])
    have hqm : q ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, hq1.le⟩
    have h1 := hmax _ (lawThin_mem_bondClosure 1 hqm (lawThin_mem_bondClosure 0 hqm hμ)) (by
      rw [lawThin_apply_top, lawThin_apply_top, ← mul_assoc, ← sq, hq2, div_mul_cancel₀ _ htop.ne'])
    rw [lawThin_fin_three_bot (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide),
      lawThin_fin_three_bot (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
      lawThin_apply_alone_self, lawThin_fin_three_alone (by decide)] at h1
    have h2 : 0 < 1 - q := sub_pos.2 hq1
    have h3 := mul_nonneg h2.le (add_nonneg (hnn (alone 1)) (hnn (alone 2)))
    have h4 := mul_nonneg h2.le (add_nonneg (hnn (alone 0)) (mul_nonneg hqm.1 (hnn (alone 2))))
    have h5 := mul_pos h2 (mul_pos h2 htop)
    linarith
  · -- a finite network is not optimal
    obtain ⟨ν, hν, h1, h2⟩ := exists_mem_bondLaws_bot_lt_top_lt h hbot htop
    exact h1.not_ge (hmax ν (bondLaws_subset_bondClosure _ hν) (hle.trans h2.le))

/-- **A missed law for every height.** For every `ζ` between `0` and `1` some law of the body with
`μ ⊤ = ζ` is not the law of a finite bond network. -/
theorem exists_mem_bondClosure_notMem_bondLaws_top_eq (hζ : ζ ∈ Set.Ioo 0 1) :
    ∃ μ ∈ bondClosure (Fin 3), μ ∉ bondLaws (Fin 3) ∧ μ ⊤ = ζ := by
  have hc : IsCompact {μ ∈ bondClosure (Fin 3) | ζ ≤ μ ⊤} :=
    (isCompact_bondClosure _).inter_right (isClosed_le continuous_const (continuous_apply ⊤))
  obtain ⟨ν, hν, h1, -⟩ := exists_le_top_bot_pos hζ
  obtain ⟨μ, ⟨h2, h3⟩, hmax⟩ := hc.exists_isMaxOn ⟨ν, hν, h1⟩
    (f := fun μ : Setoid (Fin 3) → ℝ => μ ⊥) (continuous_apply ⊥).continuousOn
  obtain ⟨h4, h5⟩ := top_eq_and_notMem_bondLaws_of_forall_le hζ h2 h3
    fun ν hν h => hmax ⟨hν, h⟩
  exact ⟨μ, h2, h5, h4⟩

/-- **Missed laws lie on the roof.** A law of the body that is not the law of a finite bond network
lies over the open base, and its height is the roof. -/
theorem eq_bodyRoof_of_notMem_bondLaws (hμ : μ ∈ bondClosure (Fin 3)) (h : μ ∉ bondLaws (Fin 3)) :
    pairProb μ ∈ openBodyBase ∧ μ ⊤ = bodyRoof (pairProb μ) := by
  obtain ⟨hsum, hP, h1, h2⟩ := mem_bondClosure_iff.1 hμ
  rw [← lawOver_pairProb hsum] at h
  have hopen : pairProb μ ∈ openBodyBase := by
    by_contra hP'
    rw [top_eq_starHeight_of_notMem hμ hP'] at h
    exact h (boundedBondLaws_subset_bondLaws _ _ (lawOver_starHeight_mem_boundedBondLaws hP hP'))
  exact ⟨hopen, h2.antisymm (not_lt.1 fun hlt =>
    h (lawOver_mem_bondLaws_of_lt_bodyRoof hopen h1 hlt))⟩

end Percolation
