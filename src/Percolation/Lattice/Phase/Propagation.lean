/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Lattice.Phase.BlockLattice
public import Percolation.Lattice.Subcritical.CorrelationLength

/-!
# The two-point function at a flat scale

Outline: `GUIDE.md` §12.15.

Let `h = 2 g + 1` be a scale at which `Lattice.FaceBound` holds with a small constant. The blocks of
the side `5 h` along two directions of `ℤ^d` behave like supercritical site percolation, so `0` is
joined to the cores of all blocks with probability at least `1 / 2` once the bonds inside the block
around `0` are open (`Lattice.half_le_bernProb_hitEvent_core`). The union bound over the sites of
the first block and of the core gives lower bounds for the two-point function `τ` that depend on `h`
and not on the distance.

* `Lattice.exists_one_le_mul_twoPoint`: near the centre of every block there is a site `y` with
  `τ(0, y) ≥ 1 / (2 ⬝ 20 ^ d h ^ (2 d))`.
* `Lattice.invCorrLength_eq_zero_of_faceBound`: the inverse correlation length vanishes.
* `Lattice.pow_le_mul_twoPoint_nsmul_step_of_faceBound`, `Lattice.pow_le_mul_twoPoint_of_faceBound`:
  a lower bound for `τ(0, x)` at the sites of the axes and at all sites, polynomial in `1 / h`.
-/

@[expose] public section

open BernoulliCube MeasureTheory

namespace Percolation.Lattice

variable {d : ℕ} {p : unitInterval} {g R : ℕ} {c : ℝ}

/-! ### Connections to all blocks -/

/-- There are at most `20 ^ d h ^ (2 d)` pairs of a site of a block and a site of a core. -/
private theorem card_cuboid_mul_card_cuboid_le (hR : 4 * (d + 5) * R ≤ 2 * g) (x y : Site d) :
    (cuboid x fun _ => 5 * g + 2).card * (cuboid y fun _ => coreRadius d g R).card ≤
      20 ^ d * (2 * g + 1) ^ (2 * d) := by
  rw [mul_assoc] at hR
  calc (cuboid x fun _ => 5 * g + 2).card * (cuboid y fun _ => coreRadius d g R).card
      ≤ (5 * (2 * g + 1)) ^ d * (4 * (2 * g + 1)) ^ d := by
        rw [card_cuboid_const, card_cuboid_const, coreRadius_def]
        gcongr <;> omega
    _ = 20 ^ d * (2 * g + 1) ^ (2 * d) := by
        rw [← mul_pow, pow_mul, ← mul_pow]
        ring

/-- **Connections to all blocks.** Let `h = 2 g + 1`, let `Lattice.FaceBound` hold with the radius
`h`, and let `i ≠ j` be two directions. Every site `5 h (m eᵢ + n eⱼ)` has a site `y` at the
distance at most `4 h` with `τ(0, y) ≥ 1 / (2 ⬝ 20 ^ d h ^ (2 d))`. -/
theorem exists_one_le_mul_twoPoint (hc : 0 ≤ c)
    (hface : FaceBound d p (2 * g + 1) (R + 1) (c ^ 3)) (hR : 4 * (d + 5) * R ≤ 2 * g)
    (hdc : (d + 5) * c ≤ 1 / 6400) {i j : Fin d} (hij : i ≠ j) (m n : ℤ) :
    ∃ y : Site d, supNorm (y - ((5 * (2 * g + 1) : ℕ) : ℤ) • (m • step i + n • step j)) ≤
      4 * (2 * g + 1) ∧ 1 ≤ 2 * 20 ^ d * ((2 * g + 1 : ℕ) : ℝ) ^ (2 * d) * twoPoint p 0 y := by
  have ha : (![i, j] : Fin 2 → Fin d).Injective := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp [hij, hij.symm]
  have hcenter : ((5 * (2 * g + 1) : ℕ) : ℤ) • (m • step i + n • step j) =
      blockCenter g ![i, j] ![m, n] := by
    simp [blockCenter]
  set Q := block g ![i, j] 0
  set T := cuboid (blockCenter g ![i, j] ![m, n]) fun _ => coreRadius d g R
  have hsum := (half_le_bernProb_hitEvent_core hc hface hR hdc ha ![m, n]).trans
    (bernProb_hitEvent_le_sum p _ T (show 0 ∈ Q by simp [Q]))
  set N : ℝ := 20 ^ d * ((2 * g + 1 : ℕ) : ℝ) ^ (2 * d) with hN
  have hN0 : 0 < N := by positivity
  have hcard : ((Q ×ˢ T).card : ℝ) ≤ N := by
    rw [Finset.card_product, hN]
    exact_mod_cast card_cuboid_mul_card_cuboid_le hR _ _
  -- some pair of sites has at least the mean value of the two-point function
  obtain ⟨⟨x, y⟩, hxy, h⟩ := Finset.exists_le_of_sum_le (s := Q ×ˢ T) (f := fun _ => 1 / (2 * N))
    (g := fun z => twoPoint p z.1 z.2) ⟨(0, blockCenter g ![i, j] ![m, n]), by simp [Q, T]⟩ <| by
      refine le_trans ?_ hsum
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 hxy
  refine ⟨y - x, supNorm_le_iff.2 fun k => ?_, ?_⟩
  · have hxk := mem_block.1 hx k
    have hyk := mem_cuboid.1 hy k
    rw [blockCenter_zero, Pi.zero_apply] at hxk
    rw [coreRadius_def] at hyk
    rw [hcenter, Pi.sub_apply, Pi.sub_apply]
    rw [mul_assoc] at hR
    simp only at hxk hyk
    omega
  · rw [mul_assoc 2, ← hN, ← twoPoint_eq_zero_sub]
    rwa [div_le_iff₀' (by positivity)] at h

/-- At a flat scale the inverse correlation length vanishes. -/
theorem invCorrLength_eq_zero_of_faceBound (hd : 2 ≤ d) (hc : 0 ≤ c)
    (hface : FaceBound d p (2 * g + 1) (R + 1) (c ^ 3)) (hR : 4 * (d + 5) * R ≤ 2 * g)
    (hdc : (d + 5) * c ≤ 1 / 6400) : invCorrLength d p = 0 := by
  by_contra hne
  have hpos : 0 < invCorrLength d p := (invCorrLength_nonneg d p).lt_of_ne' hne
  set C : ℝ := 2 * 20 ^ d * ((2 * g + 1 : ℕ) : ℝ) ^ (2 * d)
  have hC : 0 < C := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.log C / invCorrLength d p)
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  obtain ⟨y, hy, h⟩ := exists_one_le_mul_twoPoint hc hface hR hdc
    (show i ≠ j by simp [i, j]) (m + 1) 0
  -- the site `y` is at a distance at least `m` from `0`
  have hym : m ≤ supNorm y := by
    have h₁ := (natAbs_le_supNorm _ i).trans hy
    have h₂ := natAbs_le_supNorm y i
    simp only [zero_smul, add_zero, Pi.sub_apply, Pi.smul_apply, step_self, smul_eq_mul, mul_one]
      at h₁
    have h₃ : ((5 * (2 * g + 1) : ℕ) : ℤ) * (m + 1) =
        5 * (2 * g + 1) + 5 * m + 10 * ((g * m : ℕ) : ℤ) := by
      push_cast
      ring
    omega
  have h₁ : 1 ≤ C * Real.exp (-(invCorrLength d p * m)) := by
    refine h.trans (mul_le_mul_of_nonneg_left
      ((twoPoint_le_exp_neg_mul_supNorm p y).trans (Real.exp_le_exp.2 ?_)) hC.le)
    gcongr
  rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _),
    ← Real.le_log_iff_exp_le hC] at h₁
  rw [div_lt_iff₀' hpos] at hm
  exact h₁.not_gt hm

/-! ### The lower bound at all distances -/

/-- The lower bound on the axes from a flat scale `h = 2 g + 1`:
`p ^ d ≤ 2 ⬝ 60 ^ d ⬝ 10 ^ (2 d²) h ^ (2 d + 2 d²) τ(0, k eᵢ)`. -/
theorem pow_le_mul_twoPoint_nsmul_step_of_faceBound (hd : 2 ≤ d) (hp : 0 < p) (hc : 0 ≤ c)
    (hface : FaceBound d p (2 * g + 1) (R + 1) (c ^ 3)) (hR : 4 * (d + 5) * R ≤ 2 * g)
    (hdc : (d + 5) * c ≤ 1 / 6400) (i : Fin d) (k : ℕ) :
    (p : ℝ) ^ d ≤ 2 * 60 ^ d * 10 ^ (2 * d ^ 2) *
      ((2 * g + 1 : ℕ) : ℝ) ^ (2 * d + 2 * d ^ 2) * twoPoint p 0 (k • step i) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨y, hy, h⟩ := exists_one_le_mul_twoPoint hc hface hR hdc hj.symm
    ((k / (5 * (2 * g + 1)) : ℕ) : ℤ) 0
  have hl := invCorrLength_eq_zero_of_faceBound hd hc hface hR hdc
  set H := 2 * g + 1
  have hH : 1 ≤ H := by omega
  -- the correction `k eᵢ - y` has norm at most `9 h`
  have hz : supNorm (k • step i - y) ≤ 9 * H := by
    have hk : k • step i - y = (k % (5 * H)) • step i -
        (y - ((5 * H : ℕ) : ℤ) • (((k / (5 * H) : ℕ) : ℤ) • step i + (0 : ℤ) • step j)) := by
      conv_lhs => rw [← Nat.mod_add_div k (5 * H)]
      rw [zero_smul, add_zero, smul_smul, add_smul, ← Nat.cast_mul, natCast_zsmul]
      abel
    have h₁ := supNorm_sub_le ((k % (5 * H)) • step i)
      (y - ((5 * H : ℕ) : ℤ) • (((k / (5 * H) : ℕ) : ℤ) • step i + (0 : ℤ) • step j))
    rw [← hk, supNorm_nsmul_step] at h₁
    have h₂ := Nat.mod_lt k (show 0 < 5 * H by omega)
    omega
  have hz' : (p : ℝ) ^ d ≤ 3 ^ d * (10 * H) ^ (2 * d ^ 2) * twoPoint p 0 (k • step i - y) := by
    have h₁ := div_le_twoPoint_of_mul_le_one hp (x := k • step i - y) (by simp [hl])
    rw [div_le_iff₀' (by positivity)] at h₁
    refine h₁.trans ?_
    have h₂ : 1 + (supNorm (k • step i - y) : ℝ) ≤ 10 * H := by
      exact_mod_cast (show 1 + supNorm (k • step i - y) ≤ 10 * H by omega)
    have := twoPoint_nonneg p 0 (k • step i - y)
    gcongr
  have hmul := twoPoint_mul_le p y (k • step i - y)
  rw [add_sub_cancel] at hmul
  calc (p : ℝ) ^ d
      ≤ (2 * 20 ^ d * (H : ℝ) ^ (2 * d) * twoPoint p 0 y) *
          (3 ^ d * (10 * H) ^ (2 * d ^ 2) * twoPoint p 0 (k • step i - y)) :=
        hz'.trans (le_mul_of_one_le_left ((pow_nonneg p.property.1 d).trans hz') h)
    _ = 2 * 60 ^ d * 10 ^ (2 * d ^ 2) * (H : ℝ) ^ (2 * d + 2 * d ^ 2) *
          (twoPoint p 0 y * twoPoint p 0 (k • step i - y)) := by
        rw [show (60 : ℝ) = 20 * 3 by norm_num, mul_pow 20, mul_pow 10, pow_add]
        ring
    _ ≤ _ := by gcongr

/-- **A lower bound for the two-point function at all distances** from a flat scale `h = 2 g + 1`:
`p ^ (d²) ≤ (2 ⬝ 60 ^ d ⬝ 10 ^ (2 d²)) ^ d h ^ (2 d² (d + 1)) τ(0, x)` for all sites `x`. -/
theorem pow_le_mul_twoPoint_of_faceBound (hd : 2 ≤ d) (hp : 0 < p) (hc : 0 ≤ c)
    (hface : FaceBound d p (2 * g + 1) (R + 1) (c ^ 3)) (hR : 4 * (d + 5) * R ≤ 2 * g)
    (hdc : (d + 5) * c ≤ 1 / 6400) (x : Site d) :
    (p : ℝ) ^ d ^ 2 ≤ (2 * 60 ^ d * 10 ^ (2 * d ^ 2)) ^ d *
      ((2 * g + 1 : ℕ) : ℝ) ^ (2 * d ^ 2 * (d + 1)) * twoPoint p 0 x := by
  calc (p : ℝ) ^ d ^ 2 = ∏ _i : Fin d, (p : ℝ) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, sq]
    _ ≤ ∏ i, (2 * 60 ^ d * 10 ^ (2 * d ^ 2) * ((2 * g + 1 : ℕ) : ℝ) ^ (2 * d + 2 * d ^ 2) *
          twoPoint p 0 ((x i).natAbs • step i)) :=
        Finset.prod_le_prod₀ (fun _ _ => pow_nonneg p.property.1 d) fun i _ =>
          pow_le_mul_twoPoint_nsmul_step_of_faceBound hd hp hc hface hR hdc i _
    _ = (2 * 60 ^ d * 10 ^ (2 * d ^ 2)) ^ d * ((2 * g + 1 : ℕ) : ℝ) ^ (2 * d ^ 2 * (d + 1)) *
          ∏ i, twoPoint p 0 ((x i).natAbs • step i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_pow _ (_ ^ (2 * d + 2 * d ^ 2)), ← pow_mul,
          show (2 * d + 2 * d ^ 2) * d = 2 * d ^ 2 * (d + 1) by ring]
    _ ≤ _ := by
        gcongr
        exact prod_twoPoint_nsmul_step_le p x

end Percolation.Lattice
