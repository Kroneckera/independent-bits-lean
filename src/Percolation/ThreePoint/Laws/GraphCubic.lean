/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Isolation.Exponent
public import Percolation.ThreePoint.Laws.SiteLaws

/-!
# The graph cubic, and fewer laws for bond percolation than for site percolation

Outline: `GUIDE.md` §7.7. Sources: `three-point-region-star-built-connection-superunit-caps`,
identities (4) and (6); `site-percolation-framework-three-terminals`, `comparison`.

Let `μ` be a law of total mass one on three terminals with the masses `o = μ ⊥`, `xᵢ = μ (alone i)`,
`s = μ ⊤`, the isolation probabilities `Iᵢ = o + xᵢ`, and the connection probabilities
`P_{jk} = s + xᵢ`. The second inequality of `cubicRegion` with `m = max o s` is `∏ Iᵢ ≤ o ^ 2` when
`o ≥ s` and `∏ P_{jk} ≤ s ^ 2` when `s ≥ o`.

* `mem_cubicRegion_iff_isolProb`, `mem_cubicRegion_iff_connProb`: **the region in readable form**.
  With `0 < max(o, s)`, a law lies in `cubicRegion` exactly when `∏ Iᵢ ≤ o ^ 2` if `s ≤ o`, and
  exactly when `∏ P_{jk} ≤ s ^ 2` if `o ≤ s`. If both `o` and `s` are positive, one of the two
  bounds is enough (`mem_cubicRegion_iff_isolProb_or_connProb`).
* `isolProb_prod_le_or_connProb_prod_le`: **the graph cubic**. Every law of `cubicRegion`, hence
  every law in `bondClosure (Fin 3)`, satisfies `∏ Iᵢ ≤ o ^ 2` or `∏ P_{jk} ≤ s ^ 2`.
* `not_mem_bondClosure_of_masses`: the law with the masses `(6, 1, 1, 1, 3) / 12` violates the
  isolation inequality `o ^ (9 / 4) ≤ ∏ Iᵢ` of bond percolation, since `(7 / 12) ^ 4 < 1 / 8`. It
  lies in `cubicRegion`, so it is the law of a site percolation network
  (`exists_mem_siteLaws_not_mem_bondClosure`), and `bondClosure (Fin 3) ⊂ siteLaws (Fin 3)`
  (`bondClosure_ssubset_siteLaws`), by the isolation inequality `isolProb_isolationExponent`.
-/

@[expose] public section

open Finset
open scoped Percolation.Partitions goldenRatio

namespace Percolation

/-- **The graph cubic**: every law of the cubic region satisfies `I₀ I₁ I₂ ≤ (μ ⊥) ^ 2` or
`P₀₁ P₀₂ P₁₂ ≤ (μ ⊤) ^ 2`. -/
theorem isolProb_prod_le_or_connProb_prod_le {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ cubicRegion) :
    isolProb μ 0 * isolProb μ 1 * isolProb μ 2 ≤ μ ⊥ ^ 2 ∨
      connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2 ≤ μ ⊤ ^ 2 :=
  (le_total _ _).imp (isolProb_mul_le_sq hμ) (connProb_mul_le_sq hμ)

/-- If nonnegative masses `a > 0`, `xᵢ` and `b` add up to one, the bound `∏ (a + xᵢ) ≤ a ^ 2`
contains the bound `x₀ x₁ + x₀ x₂ + x₁ x₂ ≤ a b`. -/
private theorem sum_mul_le_of_prod_le {a b : ℝ} {x : Fin 3 → ℝ} (ha : 0 < a) (hx : ∀ i, 0 ≤ x i)
    (hsum : a + ∑ i, x i + b = 1) (h : ∏ i, (a + x i) ≤ a ^ 2) :
    x 0 * x 1 + x 0 * x 2 + x 1 * x 2 ≤ a * b := by
  have h3 := mul_nonneg (mul_nonneg (hx 0) (hx 1)) (hx 2)
  have hid := sq_sub_prod_eq_of_sum_eq_one hsum
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := a) (by linarith) ha)

/-- **The cubic region in readable form, when `⊥` is the heavier extreme**: a law of three
terminals with nonnegative masses of total one and `μ ⊤ ≤ μ ⊥`, `0 < μ ⊥`, lies in `cubicRegion`
exactly when `I_a I_b I_c ≤ (μ ⊥) ^ 2`. The condition `x_a x_b + x_a x_c + x_b x_c ≤ o s` of the
region is then automatic. -/
theorem mem_cubicRegion_iff_isolProb {μ : Setoid (Fin 3) → ℝ} (hμ : ∀ π, 0 ≤ μ π)
    (hsum : ∑ π, μ π = 1) (hpos : 0 < μ ⊥) (hle : μ ⊤ ≤ μ ⊥) :
    μ ∈ cubicRegion ↔ isolProb μ 0 * isolProb μ 1 * isolProb μ 2 ≤ μ ⊥ ^ 2 := by
  refine ⟨fun h => isolProb_mul_le_sq h hle, fun h => ⟨hμ, hsum, ?_, ?_⟩⟩
  · rw [sum_setoid_fin_three] at hsum
    exact sum_mul_le_of_prod_le hpos (fun i => hμ (alone i)) (by linarith) (prod_isolProb_eq μ ▸ h)
  · rwa [max_eq_left hle, ← prod_isolProb_eq]

/-- **The cubic region in readable form, when `⊤` is the heavier extreme**: a law of three
terminals with nonnegative masses of total one and `μ ⊥ ≤ μ ⊤`, `0 < μ ⊤`, lies in `cubicRegion`
exactly when `P_ab P_ac P_bc ≤ (μ ⊤) ^ 2`. The condition `x_a x_b + x_a x_c + x_b x_c ≤ o s` of the
region is then automatic. -/
theorem mem_cubicRegion_iff_connProb {μ : Setoid (Fin 3) → ℝ} (hμ : ∀ π, 0 ≤ μ π)
    (hsum : ∑ π, μ π = 1) (hpos : 0 < μ ⊤) (hle : μ ⊥ ≤ μ ⊤) :
    μ ∈ cubicRegion ↔ connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2 ≤ μ ⊤ ^ 2 := by
  refine ⟨fun h => connProb_mul_le_sq h hle, fun h => ⟨hμ, hsum, ?_, ?_⟩⟩
  · rw [sum_setoid_fin_three] at hsum
    rw [mul_comm (μ ⊥)]
    exact sum_mul_le_of_prod_le hpos (fun i => hμ (alone i)) (by linarith) (prod_connProb_eq μ ▸ h)
  · rwa [max_eq_right hle, ← prod_connProb_eq]

/-- **The cubic region in readable form.** If the five masses are nonnegative with sum one, and the
masses at `⊥` and `⊤` are positive, then the law lies in `cubicRegion` exactly when
`I₀ I₁ I₂ ≤ (μ ⊥) ^ 2` or `P₀₁ P₀₂ P₁₂ ≤ (μ ⊤) ^ 2`. -/
theorem mem_cubicRegion_iff_isolProb_or_connProb {μ : Setoid (Fin 3) → ℝ} (hμ : ∀ π, 0 ≤ μ π)
    (hsum : ∑ π, μ π = 1) (hbot : 0 < μ ⊥) (htop : 0 < μ ⊤) :
    μ ∈ cubicRegion ↔ isolProb μ 0 * isolProb μ 1 * isolProb μ 2 ≤ μ ⊥ ^ 2 ∨
      connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2 ≤ μ ⊤ ^ 2 := by
  refine ⟨isolProb_prod_le_or_connProb_prod_le, fun h => ?_⟩
  -- the two differences are `o H - x₀ x₁ x₂` and `w H - x₀ x₁ x₂` with the same `H`
  have hsum' := hsum
  rw [sum_setoid_fin_three] at hsum'
  have h1 := sq_sub_prod_eq_of_sum_eq_one (a := μ ⊥) (b := μ ⊤) (x := fun i => μ (alone i))
    (by linarith)
  have h2 := sq_sub_prod_eq_of_sum_eq_one (a := μ ⊤) (b := μ ⊥) (x := fun i => μ (alone i))
    (by linarith)
  have hx : ∀ i, 0 ≤ μ (alone i) := fun i => hμ _
  rw [prod_isolProb_eq, prod_connProb_eq] at h
  have hH : 0 ≤ μ ⊥ * μ ⊤ - (μ (alone 0) * μ (alone 1) + μ (alone 0) * μ (alone 2) +
      μ (alone 1) * μ (alone 2)) := by
    refine sub_nonneg.2 (h.elim (sum_mul_le_of_prod_le hbot hx (by linarith)) fun h => ?_)
    rw [mul_comm (μ ⊥)]
    exact sum_mul_le_of_prod_le htop hx (by linarith) h
  rcases le_total (μ ⊤) (μ ⊥) with hle | hle
  · rw [mem_cubicRegion_iff_isolProb hμ hsum hbot hle, prod_isolProb_eq]
    refine h.elim id fun h => ?_
    linarith [mul_le_mul_of_nonneg_right hle hH]
  · rw [mem_cubicRegion_iff_connProb hμ hsum htop hle, prod_connProb_eq]
    refine h.elim (fun h => ?_) id
    linarith [mul_le_mul_of_nonneg_right hle hH]

/-- The isolation exponent for three terminals is `9 / 4`. -/
theorem isolationExponent_three : isolationExponent 3 = 9 / 4 := by
  have h := isolationExponent_add_two 1
  norm_num [isolationExponent_two] at h
  linarith

/-- **A law outside the closed law space of bond percolation.** By the isolation inequality with
the exponent `9 / 4`, no law in `bondClosure (Fin 3)` has the masses `1 / 2` at `⊥` and `1 / 12`
at each `alone i`: the isolation probabilities `7 / 12` are too small. -/
theorem not_mem_bondClosure_of_masses {μ : Setoid (Fin 3) → ℝ} (hbot : μ ⊥ = 1 / 2)
    (halone : ∀ i, μ (alone i) = 1 / 12) :
    μ ∉ bondClosure (Fin 3) := by
  intro hμ
  have h₁ := isolProb_isolationExponent hμ
  rw [Fintype.card_fin, isolationExponent_three, Fin.prod_univ_three, isolProb_fin_three,
    isolProb_fin_three, isolProb_fin_three, hbot, halone, halone, halone] at h₁
  -- raise both sides to the fourth power
  have h₂ : ((1 / 2 : ℝ) ^ (9 / 4 : ℝ)) ^ 4 = (1 / 2) ^ 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h₃ : ((1 / 2 + 1 / 12 : ℝ) * (1 / 2 + 1 / 12) * (1 / 2 + 1 / 12)) ^ 4 < (1 / 2) ^ 9 := by
    have h₄ : ((7 : ℝ) / 12) ^ 4 < 1 / 8 := by norm_num
    calc _ = (((7 : ℝ) / 12) ^ 4) ^ 3 := by ring
      _ < (1 / 8) ^ 3 := by gcongr
      _ = (1 / 2) ^ 9 := by norm_num
  have h₅ := pow_le_pow_left₀ (by positivity) h₁ 4
  linarith

/-- The law with the masses `(6, 1, 1, 1, 3) / 12` lies in the cubic region. -/
theorem exists_mem_cubicRegion_masses : ∃ μ ∈ cubicRegion,
    μ ⊥ = 1 / 2 ∧ (∀ i, μ (alone i) = 1 / 12) ∧ μ ⊤ = 1 / 4 := by
  classical
  have htb : (⊤ : Setoid (Fin 3)) ≠ ⊥ := fun h =>
    absurd (h.le (trivial : (⊤ : Setoid (Fin 3)) 0 1)) (by decide : ¬(0 : Fin 3) = 1)
  set μ : Setoid (Fin 3) → ℝ := fun π => if π = ⊥ then 1 / 2 else if π = ⊤ then 1 / 4 else 1 / 12
  have hbot : μ ⊥ = 1 / 2 := by simp [μ]
  have htop : μ ⊤ = 1 / 4 := by simp [μ, htb]
  have halone : ∀ i, μ (alone i) = 1 / 12 := fun i => by
    simp [μ, alone_fin_three_ne_bot, alone_fin_three_ne_top]
  refine ⟨μ, ?_, hbot, halone, htop⟩
  rw [mem_cubicRegion_iff_coords, hbot, htop, halone, halone, halone,
    max_eq_left (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
  exact ⟨by norm_num, by norm_num, fun i => by rw [halone]; norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- **The witness**: the law with the masses `(6, 1, 1, 1, 3) / 12` is the law of a site percolation
network and lies outside the closed law space of bond percolation. -/
theorem exists_mem_siteLaws_not_mem_bondClosure :
    ∃ μ ∈ siteLaws (Fin 3), μ ∉ bondClosure (Fin 3) ∧
      μ ⊥ = 1 / 2 ∧ (∀ i, μ (alone i) = 1 / 12) ∧ μ ⊤ = 1 / 4 := by
  obtain ⟨μ, hμ, hbot, halone, htop⟩ := exists_mem_cubicRegion_masses
  exact ⟨μ, siteLaws_fin_three ▸ hμ, not_mem_bondClosure_of_masses hbot halone, hbot, halone,
    htop⟩

/-- **Bond percolation has fewer laws of three terminals than site percolation**, also after
passing to the closure: `bondClosure (Fin 3) ⊂ siteLaws (Fin 3)`, with the law of masses
`(6, 1, 1, 1, 3) / 12` in the difference (`exists_mem_siteLaws_not_mem_bondClosure`). It is also
the case `|T| = 3`, `k = 2` of the strict hierarchy `closure_rankLaws_ssubset`. -/
theorem bondClosure_ssubset_siteLaws :
    bondClosure (Fin 3) ⊂ siteLaws (Fin 3) := by
  obtain ⟨μ, hμ, hμ', -⟩ := exists_mem_siteLaws_not_mem_bondClosure
  exact (Set.ssubset_iff_of_subset (siteLaws_fin_three ▸ bondClosure_subset_cubicRegion)).2
    ⟨μ, hμ, hμ'⟩

/-! ### Isolation fails for hyperedges -/

/-- The law with the masses `1 / 2` at `⊥` and at `⊤` and `0` at each `alone i` lies in the cubic
region: it is the law of one hyperedge that contains the three terminals and is open with
probability `1 / 2`. -/
theorem exists_mem_cubicRegion_half_half : ∃ μ ∈ cubicRegion,
    μ ⊥ = 1 / 2 ∧ (∀ i, μ (alone i) = 0) ∧ μ ⊤ = 1 / 2 := by
  classical
  have htb : (⊤ : Setoid (Fin 3)) ≠ ⊥ := fun h =>
    absurd (h.le (trivial : (⊤ : Setoid (Fin 3)) 0 1)) (by decide : ¬(0 : Fin 3) = 1)
  set μ : Setoid (Fin 3) → ℝ := fun π => if π = ⊥ then 1 / 2 else if π = ⊤ then 1 / 2 else 0
  have hbot : μ ⊥ = 1 / 2 := by simp [μ]
  have htop : μ ⊤ = 1 / 2 := by simp [μ, htb]
  have halone : ∀ i, μ (alone i) = 0 := fun i => by
    simp [μ, alone_fin_three_ne_bot, alone_fin_three_ne_top]
  refine ⟨μ, ?_, hbot, halone, htop⟩
  rw [mem_cubicRegion_iff_coords, hbot, htop, halone, halone, halone, max_self]
  exact ⟨by norm_num, by norm_num, fun i => by rw [halone], by norm_num, by norm_num, by norm_num⟩

/-- **The golden-ratio isolation inequality fails for hyperedges**: the law of one hyperedge that
contains three terminals and is open with probability `1 / 2` has `o = 1 / 2` and
`∏ᵢ Iᵢ = 1 / 8 < o ^ (φ ^ 2)`, since `φ ^ 2 = φ + 1 < 3`. For bond percolation
`o ^ (φ ^ 2) ≤ ∏ᵢ Iᵢ` (`isolProb_goldenRatio`). -/
theorem exists_mem_hyperLaws_prod_isolProb_lt :
    ∃ μ ∈ hyperLaws (Fin 3), ∏ i, isolProb μ i < μ ⊥ ^ (φ ^ 2) := by
  obtain ⟨μ, hμ, hbot, halone, -⟩ := exists_mem_cubicRegion_half_half
  refine ⟨μ, ?_, ?_⟩
  · rw [← siteLaws_eq_hyperLaws, siteLaws_fin_three]
    exact hμ
  · rw [Fin.prod_univ_three, isolProb_fin_three, isolProb_fin_three, isolProb_fin_three, hbot,
      halone, halone, halone]
    have hφ : φ ^ 2 < (3 : ℕ) := by
      rw [Real.goldenRatio_sq]
      push_cast
      linarith [Real.goldenRatio_lt_two]
    calc (1 / 2 + 0) * (1 / 2 + 0) * (1 / 2 + 0) = (1 / 2 : ℝ) ^ ((3 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          norm_num
      _ < (1 / 2 : ℝ) ^ (φ ^ 2) := Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hφ

end Percolation
