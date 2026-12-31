/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Percolation.Tools.Analysis.SeminormExtension

/-!
# Rigidity of a clock

Mathlib-only tool. Outline: `GUIDE.md` §1.13.

A *clock* consists of points `y z` in `ℝ ^ d` for the grid points `z ∈ {0, …, m} ^ d`, with
`y 0 = 0`, and of two sensors `t i`, `t' i` for every coordinate `i`. For a seminorm `N` it is read
by the differences `N (y z - t i) - N (t i)`, which should be `z i`, and
`N (y z - t' i) - N (t' i)`, which should be `-z i`, all up to an error `ε`.

* `Percolation.norm_clock_sub_sum_le`: if `N x ≤ d * ‖x‖`, `‖y z‖ ≤ 2 * d * m` (sup norm) and
  `m > 2 * d * (17 * d ^ 3) ^ (d - 1)`, then `y z` is the linear combination `∑ j, z j • y (e j)`
  up to an explicit multiple of `ε`.
* `Percolation.abs_clock_two_sub_two_mul_le`: therefore `N (y (2 • e j))` and `2 * N (y (e j))`
  differ by at most `clockConst d m * ε`.

No bound on `ε` and no lower bound on `N` are needed, and `N` may be far from strictly convex.

In the proof, let `g`, `g'` be subgradients at `y z` of the convex functions `N (· - t i)` and
`N (· - t' i)`. The readings give `(g + g') (y u - y z) ≤ 4 * ε` for all grid points `u`. If for
every `z` some `g + g'` had an entry above `16 * d * ε`, then two of the `(m + 1) ^ d` points would
share the index and the sign of the largest entry and, up to `1 / (4 * d ^ 2)`, all other
coordinates of `y` (`exists_ne_abs_sub_lt`); the two inequalities would bring them closer than
`1 / (2 * d)`, while the readings keep them `1 / (2 * d)` apart. So at some `z` all sums `g + g'`
are small, and there the functionals `g` satisfy `g (y u) = u i` up to a multiple of `ε`. So they
nearly form the dual basis of the vectors `y (e j)`, and a vector on which all of them are small is
small (`norm_le_of_abs_dual_le`).
-/

@[expose] public section

open Finset

namespace Percolation

variable {d m : ℕ}

/-- The number of records of grid points is below the number of grid points. -/
private theorem card_record_lt (hd : 0 < d) (hm : 2 * d * (17 * d ^ 3) ^ (d - 1) < m) :
    d * (2 * (17 * d ^ 3 * m) ^ (d - 1)) < (m + 1) ^ d := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm
  calc d * (2 * (17 * d ^ 3 * m) ^ (d - 1))
      = (2 * d * (17 * d ^ 3) ^ (d - 1)) * m ^ (d - 1) := by rw [mul_pow]; ring
    _ < m * m ^ (d - 1) := mul_lt_mul_of_pos_right hm (pow_pos hm0 _)
    _ = m ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
    _ < (m + 1) ^ d := Nat.pow_lt_pow_left (Nat.lt_succ_self m) hd.ne'

/-- A product of `1` at one index and `B` elsewhere. -/
private theorem prod_ite_eq_pow (k : Fin d) (B : ℕ) :
    ∏ j : Fin d, (if j = k then 1 else B) = B ^ (d - 1) := by
  rw [prod_ite]
  simp [filter_eq', filter_ne', card_erase_of_mem]

/-- The records of the pigeonhole argument: an index `k`, a sign, and a natural number below `B`
for every index other than `k`. -/
private def records (d B : ℕ) : Finset (Σ _ : Fin d, Bool × (Fin d → ℕ)) :=
  univ.sigma fun k => univ ×ˢ Fintype.piFinset fun j => if j = k then {0} else range B

private theorem card_records (d B : ℕ) : (records d B).card = d * (2 * B ^ (d - 1)) := by
  have h : ∀ k : Fin d, ((univ : Finset Bool) ×ˢ Fintype.piFinset fun j =>
      if j = k then {0} else range B).card = 2 * B ^ (d - 1) := fun k => by
    rw [card_product, Fintype.card_piFinset, card_univ, Fintype.card_bool, ← prod_ite_eq_pow k B]
    exact congrArg _ (prod_congr rfl fun j _ => by split_ifs <;> simp)
  simp only [records, card_sigma, h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Two nonnegative numbers with the same integer part differ by less than one. -/
private theorem abs_sub_lt_one_of_natFloor_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| < 1 := by
  refine Int.abs_sub_lt_one_of_floor_eq_floor ?_
  rw [← Int.natCast_floor_eq_floor ha, ← Int.natCast_floor_eq_floor hb, h]

/-- Pigeonhole: among the `(m + 1) ^ d` grid points, two different ones have the same index `k z`,
the same sign `σ z`, and nearly the same coordinates of `y` off that index. -/
private theorem exists_ne_abs_sub_lt (hd : 0 < d) (hm : 2 * d * (17 * d ^ 3) ^ (d - 1) < m)
    {y : (Fin d → ℕ) → Fin d → ℝ} (hy : ∀ z, (∀ i, z i ≤ m) → ∀ j, |y z j| ≤ 2 * d * m)
    (k : (Fin d → ℕ) → Fin d) (σ : (Fin d → ℕ) → Bool) :
    ∃ z z', (∀ i, z i ≤ m) ∧ (∀ i, z' i ≤ m) ∧ z ≠ z' ∧ k z = k z' ∧ σ z = σ z' ∧
      ∀ j, j ≠ k z → |y z' j - y z j| < 1 / (4 * (d : ℝ) ^ 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le _).trans_lt hm
  have h4 : (0 : ℝ) < 4 * (d : ℝ) ^ 2 := by positivity
  -- the rescaled coordinates, whose integer parts are recorded
  let x : (Fin d → ℕ) → Fin d → ℝ := fun z j => (y z j + 2 * d * m) * (4 * (d : ℝ) ^ 2)
  have hpos : ∀ z, (∀ i, z i ≤ m) → ∀ j, 0 ≤ x z j := fun z hz j =>
    mul_nonneg (by linarith [(abs_le.1 (hy z hz j)).1]) h4.le
  have hlt : ∀ z, (∀ i, z i ≤ m) → ∀ j, ⌊x z j⌋₊ < 17 * d ^ 3 * m := fun z hz j => by
    rw [Nat.floor_lt (hpos z hz j)]
    calc x z j ≤ 4 * d * m * (4 * (d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (hy z hz j)).2]) h4.le
      _ = 16 * ((d : ℝ) ^ 3 * m) := by ring
      _ < 17 * ((d : ℝ) ^ 3 * m) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = (17 * d ^ 3 * m : ℕ) := by push_cast; ring
  have hgrid : ∀ z, z ∈ Fintype.piFinset (fun _ : Fin d => range (m + 1)) ↔ ∀ i, z i ≤ m :=
    fun z => by simp
  obtain ⟨z, hz, z', hz', hne, h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Fintype.piFinset fun _ : Fin d => range (m + 1)) (t := records d (17 * d ^ 3 * m))
    (f := fun z => ⟨k z, σ z, fun j => if j = k z then 0 else ⌊x z j⌋₊⟩)
    (by rw [card_records, Fintype.card_piFinset_const, card_range]; exact card_record_lt hd hm)
    fun z hz => mem_sigma.2 ⟨mem_univ _, mem_product.2 ⟨mem_univ _,
      Fintype.mem_piFinset.2 fun j => by
        dsimp only
        split_ifs
        · exact mem_singleton_self 0
        · exact mem_range.2 (hlt z ((hgrid z).1 hz) j)⟩⟩
  rw [hgrid] at hz hz'
  obtain ⟨hk, h⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨hσ, h⟩ := Prod.mk.inj (eq_of_heq h)
  refine ⟨z, z', hz, hz', hne, hk, hσ, fun j hj => ?_⟩
  have hfloor : ⌊x z j⌋₊ = ⌊x z' j⌋₊ := by
    simpa only [hj, hk ▸ hj, ↓reduceIte] using congrFun h j
  have h1 := abs_sub_lt_one_of_natFloor_eq (hpos z' hz' j) (hpos z hz j) hfloor.symm
  rwa [← sub_mul, add_sub_add_right_eq_sub, abs_mul, abs_of_pos h4, ← lt_div_iff₀ h4] at h1

/-- A bound on a sum gives a bound on one term when the other terms are small. -/
private theorem le_of_sum_le_of_abs_le (k : Fin d) {g : Fin d → ℝ} {c S : ℝ}
    (hc : ∀ j, j ≠ k → |g j| ≤ c) (hS : ∑ j, g j ≤ S) : g k ≤ S + (d - 1) * c := by
  have hlow : (univ.erase k).card • -c ≤ ∑ j ∈ univ.erase k, g j :=
    card_nsmul_le_sum _ _ _ fun j hj => (abs_le.1 (hc j (ne_of_mem_erase hj))).1
  rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pred k.pos] at hlow
  linarith [add_sum_erase univ g (mem_univ k)]

/-- The margin of the pigeonhole argument. -/
private theorem pigeonhole_margin {δ : ℝ} (hδ : 1 ≤ δ) :
    1 / (4 * δ) + (δ - 1) * (1 / (4 * δ ^ 2)) < 1 / (2 * δ) ∧ 1 / (4 * δ ^ 2) ≤ 1 / (2 * δ) := by
  have hδ0 : 0 < δ := one_pos.trans_le hδ
  have h : 1 / (4 * δ) + (δ - 1) * (1 / (4 * δ ^ 2)) = 1 / (2 * δ) - 1 / (4 * δ ^ 2) := by
    field_simp
    ring
  refine ⟨h ▸ sub_lt_self _ (by positivity), one_div_le_one_div_of_le (by positivity) ?_⟩
  linarith [le_self_pow₀ hδ two_ne_zero]

/-- Two numbers of absolute value one with the same sign are equal. -/
private theorem eq_of_abs_eq_one {x y : ℝ} (hx : |x| = 1) (hy : |y| = 1) (h : 0 < x ↔ 0 < y) :
    x = y := by
  rcases (abs_eq zero_le_one).1 hx with rfl | rfl <;>
    rcases (abs_eq zero_le_one).1 hy with rfl | rfl <;> first | rfl | norm_num at h

/-- Among the images `y z` of the `(m + 1) ^ d` grid points in the cube of radius `2 * d * m`, if
they are `1 / (2 * d)` separated, some `y z` is not nearly maximal in the given direction `a z`. -/
private theorem exists_lt_sum_mul_sub (hd : 0 < d) (hm : 2 * d * (17 * d ^ 3) ^ (d - 1) < m)
    {y : (Fin d → ℕ) → Fin d → ℝ} (hy : ∀ z, (∀ i, z i ≤ m) → ‖y z‖ ≤ 2 * d * m)
    (hsep : ∀ z z', (∀ i, z i ≤ m) → (∀ i, z' i ≤ m) → z ≠ z' → 1 / (2 * d) ≤ ‖y z - y z'‖)
    {a : (Fin d → ℕ) → Fin d → ℝ} (ha : ∀ z, (∀ i, z i ≤ m) → ‖a z‖ = 1) :
    ∃ z z', (∀ i, z i ≤ m) ∧ (∀ i, z' i ≤ m) ∧
      1 / (4 * d) < ∑ k, a z k * (y z' k - y z k) := by
  by_contra! H
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  -- an entry of absolute value one of each direction
  choose k hk using fun z => Finite.exists_max fun j => ‖a z j‖
  have hle : ∀ z, (∀ i, z i ≤ m) → ∀ j, |a z j| ≤ 1 := fun z hz j =>
    ha z hz ▸ norm_le_pi_norm (a z) j
  have hone : ∀ z, (∀ i, z i ≤ m) → |a z (k z)| = 1 := fun z hz =>
    (hle z hz _).antisymm (ha z hz ▸ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (hk z))
  obtain ⟨z, z', hz, hz', hne, hkz, hσ, hnear⟩ := exists_ne_abs_sub_lt hd hm
    (fun z hz j => (norm_le_pi_norm (y z) j).trans (hy z hz)) k fun z => decide (0 < a z (k z))
  have hsign : a z' (k z) = a z (k z) :=
    eq_of_abs_eq_one (hkz ▸ hone z' hz') (hone z hz) (hkz ▸ (decide_eq_decide.1 hσ).symm)
  -- both directions bound the difference of the points at the common index
  have hterm : ∀ w w', (∀ i, w i ≤ m) → (∀ i, w' i ≤ m) →
      (∀ j, j ≠ k z → |y w' j - y w j| < 1 / (4 * (d : ℝ) ^ 2)) →
      a w (k z) * (y w' (k z) - y w (k z)) ≤
        1 / (4 * d) + (d - 1) * (1 / (4 * (d : ℝ) ^ 2)) := fun w w' hw hw' hww' =>
    le_of_sum_le_of_abs_le (k z) (g := fun j => a w j * (y w' j - y w j)) (fun j hj => by
      rw [abs_mul]
      exact (mul_le_mul (hle w hw j) (hww' j hj).le (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)) (H w w' hw hw')
  have h1 := hterm z z' hz hz' hnear
  have h2 := hterm z' z hz' hz fun j hj => by rw [abs_sub_comm]; exact hnear j hj
  rw [hsign] at h2
  obtain ⟨hmargin, hmargin'⟩ := pigeonhole_margin (δ := d) (by exact_mod_cast hd)
  refine (hsep z' z hz' hz hne.symm).not_gt
    ((pi_norm_lt_iff (by positivity)).2 fun j => ?_)
  rw [Pi.sub_apply, Real.norm_eq_abs]
  rcases eq_or_ne j (k z) with rfl | hj
  · have h : |y z' (k z) - y z (k z)| = |a z (k z) * (y z' (k z) - y z (k z))| := by
      rw [abs_mul, hone z hz, one_mul]
    refine h.trans_lt ((abs_le.2 ⟨neg_le.2 ?_, h1⟩).trans_lt hmargin)
    rwa [← mul_neg, neg_sub]
  · exact (hnear j hj).trans_le hmargin'

/-- Linear functionals that nearly form the dual basis of `v` control the norm. -/
private theorem norm_le_of_abs_dual_le {v : Fin d → Fin d → ℝ} {g : Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ}
    {η R : ℝ} (hη : d * η ≤ 1 / 2) (hv : ∀ j, ‖v j‖ ≤ R)
    (hg : ∀ i j, |g i (v j) - Pi.single (M := fun _ => ℝ) j 1 i| ≤ η) {w : Fin d → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hw : ∀ i, |g i w| ≤ r) : ‖w‖ ≤ 2 * d * R * r := by
  set Y : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    ∑ j, (LinearMap.proj j : (Fin d → ℝ) →ₗ[ℝ] ℝ).smulRight (v j) with hYdef
  have hY : ∀ c, Y c = ∑ j, c j • v j := fun c => by simp [hYdef, LinearMap.sum_apply]
  have hbound : ∀ c i, |g i (Y c) - c i| ≤ ‖c‖ / 2 := by
    intro c i
    have e : g i (Y c) - c i = ∑ j, c j * (g i (v j) - Pi.single (M := fun _ => ℝ) j 1 i) := by
      simp only [hY, map_sum, map_smul, smul_eq_mul, mul_sub, sum_sub_distrib]
      congr 1
      simp [Pi.single_apply]
    rw [e]
    calc |∑ j, c j * (g i (v j) - Pi.single (M := fun _ => ℝ) j 1 i)|
        ≤ ∑ j, |c j * (g i (v j) - Pi.single (M := fun _ => ℝ) j 1 i)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, ‖c‖ * η := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul]
          have hcj : |c j| ≤ ‖c‖ := by
            rw [← Real.norm_eq_abs]; exact norm_le_pi_norm c j
          exact mul_le_mul hcj (hg i j) (abs_nonneg _) (norm_nonneg c)
      _ = (d : ℝ) * (‖c‖ * η) := by simp
      _ = (d * η) * ‖c‖ := by ring
      _ ≤ (1 / 2) * ‖c‖ := mul_le_mul_of_nonneg_right hη (norm_nonneg c)
      _ = ‖c‖ / 2 := by ring
  -- so the coefficients of a vector on which the functionals are small are small
  have hle : ∀ c : Fin d → ℝ, ∀ r, 0 ≤ r → (∀ i, |g i (Y c)| ≤ r) → ‖c‖ ≤ 2 * r := by
    intro c r hr h
    have : ‖c‖ ≤ r + ‖c‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub (c i) (g i (Y c)), abs_sub_comm (c i) (g i (Y c)),
        hbound c i, h i]
    linarith
  have hinj : Function.Injective Y := (injective_iff_map_eq_zero Y).2 fun c hc =>
    norm_le_zero_iff.1 ((hle c 0 le_rfl fun i => by simp [hc]).trans_eq (mul_zero 2))
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hinj w
  have hcn : ‖c‖ ≤ 2 * r := hle c r hr (hc ▸ hw)
  rw [← hc, hY]
  calc ‖∑ j, c j • v j‖ ≤ ∑ j, ‖c j • v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, (2 * r) * R := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_smul]
        have hcj : ‖c j‖ ≤ 2 * r := le_trans (norm_le_pi_norm c j) hcn
        exact mul_le_mul hcj (hv j) (norm_nonneg _) (by linarith)
    _ = 2 * d * R * r := by simp; ring

section Clock

variable {N : Seminorm ℝ (Fin d → ℝ)} {y : (Fin d → ℕ) → Fin d → ℝ} {t t' : Fin d → Fin d → ℝ}
  {ε : ℝ}

/-- The readings separate the points of a clock. -/
private theorem one_div_le_norm_sub (hd : 0 < d) (hN : ∀ x, N x ≤ d * ‖x‖)
    (ht : ∀ z, (∀ i, z i ≤ m) → ∀ i, |N (y z - t i) - N (t i) - z i| ≤ ε) (hε : ε ≤ 1 / 4)
    {z z' : Fin d → ℕ} (hz : ∀ i, z i ≤ m) (hz' : ∀ i, z' i ≤ m) (hne : z ≠ z') :
    1 / (2 * d) ≤ ‖y z - y z'‖ := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ z' i := by
    by_contra h
    exact hne (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have h1 : (1 : ℝ) ≤ |(z i : ℝ) - z' i| := by
    rcases lt_or_gt_of_ne hi with h | h
    · have : (z i : ℝ) + 1 ≤ z' i := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_abs.2 (Or.inr (by linarith))
    · have : (z' i : ℝ) + 1 ≤ z i := by exact_mod_cast Nat.succ_le_of_lt h
      exact le_abs.2 (Or.inl (by linarith))
  have hA : N (y z - t i) ≤ N (y z' - t i) + N (y z - y z') := by
    have := map_add_le_add N (y z' - t i) (y z - y z')
    rwa [show y z' - t i + (y z - y z') = y z - t i by abel] at this
  have hB : N (y z' - t i) ≤ N (y z - t i) + N (y z - y z') := by
    have := map_add_le_add N (y z - t i) (y z' - y z)
    rwa [show y z - t i + (y z' - y z) = y z' - t i by abel, ← neg_sub (y z) (y z'),
      map_neg_eq_map] at this
  have e1 := abs_le.1 (ht z hz i)
  have e2 := abs_le.1 (ht z' hz' i)
  have key : |(z i : ℝ) - z' i| ≤ 2 * ε + N (y z - y z') := by
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hC := hN (y z - y z')
  rw [div_le_iff₀ (mul_pos (by norm_num) hd')]
  have : ‖y z - y z'‖ * (2 * d) = 2 * (d * ‖y z - y z'‖) := by ring
  rw [this]
  linarith [le_abs_self ((z i : ℝ) - z' i), hε]

/-- The convex function `u ↦ N (u - s)` has a linear subgradient at every point `x`. -/
private theorem exists_subgradient (N : Seminorm ℝ (Fin d → ℝ)) (s x : Fin d → ℝ) :
    ∃ g : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ u, g (u - x) ≤ N (u - s) - N (x - s) := by
  obtain ⟨g, hle, hg⟩ := N.exists_dual_le_and_apply_eq (x - s)
  refine ⟨g, fun u => ?_⟩
  rw [← hg, ← sub_sub_sub_cancel_right u x s, map_sub]
  exact sub_le_sub_right ((le_abs_self _).trans (hle _)) _

/-- A linear functional in coordinates. -/
private theorem apply_eq_sum_single (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x : Fin d → ℝ) :
    f x = ∑ k, f (Pi.single k 1) * x k := by
  conv_lhs => rw [← univ_sum_single x, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

/-- The two opposite supporting functionals at `y z` grow in opposite directions on the clock. -/
private theorem apply_sub_le (ht : ∀ z, (∀ i, z i ≤ m) → ∀ i, |N (y z - t i) - N (t i) - z i| ≤ ε)
    (ht' : ∀ z, (∀ i, z i ≤ m) → ∀ i, |N (y z - t' i) - N (t' i) + z i| ≤ ε)
    {g g' : (Fin d → ℝ) →ₗ[ℝ] ℝ} {z u : Fin d → ℕ} (hz : ∀ i, z i ≤ m) (hu : ∀ i, u i ≤ m)
    {i : Fin d} (hg : g (y u - y z) ≤ N (y u - t i) - N (y z - t i))
    (hg' : g' (y u - y z) ≤ N (y u - t' i) - N (y z - t' i)) :
    g (y u - y z) ≤ u i - z i + 2 * ε ∧ g' (y u - y z) ≤ -(u i - z i) + 2 * ε := by
  have h1 := abs_le.1 (ht z hz i)
  have h2 := abs_le.1 (ht u hu i)
  have h3 := abs_le.1 (ht' z hz i)
  have h4 := abs_le.1 (ht' u hu i)
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- At some grid point the supporting functionals of the two opposite sensors nearly cancel, for
all coordinates at once. -/
private theorem exists_abs_add_le (hd : 0 < d) (hm : 2 * d * (17 * d ^ 3) ^ (d - 1) < m)
    (hN : ∀ x, N x ≤ d * ‖x‖) (hy : ∀ z, (∀ i, z i ≤ m) → ‖y z‖ ≤ 2 * d * m)
    (ht : ∀ z, (∀ i, z i ≤ m) → ∀ i, |N (y z - t i) - N (t i) - z i| ≤ ε)
    (ht' : ∀ z, (∀ i, z i ≤ m) → ∀ i, |N (y z - t' i) - N (t' i) + z i| ≤ ε) (hε : ε ≤ 1 / 4)
    {g g' : (Fin d → ℕ) → Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ}
    (hg : ∀ z i u, g z i (u - y z) ≤ N (u - t i) - N (y z - t i))
    (hg' : ∀ z i u, g' z i (u - y z) ≤ N (u - t' i) - N (y z - t' i)) :
    ∃ z, (∀ i, z i ≤ m) ∧
      ∀ i k, |g z i (Pi.single k 1) + g' z i (Pi.single k 1)| ≤ 16 * d * ε := by
  by_contra! H
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  choose! i k hik using H
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (ht 0 (fun _ => Nat.zero_le _) ⟨0, hd⟩)
  -- the sum of the two functionals that violates the claim at `z`, as a vector
  obtain ⟨c, hc⟩ : ∃ c : (Fin d → ℕ) → Fin d → ℝ, ∀ z l,
      c z l = g z (i z) (Pi.single l 1) + g' z (i z) (Pi.single l 1) := ⟨_, fun _ _ => rfl⟩
  have hcn : ∀ z, (∀ j, z j ≤ m) → 16 * d * ε < ‖c z‖ := fun z hz =>
    (hik z hz).trans_le (by rw [← hc, ← Real.norm_eq_abs]; exact norm_le_pi_norm _ _)
  have hc0 : ∀ z, (∀ j, z j ≤ m) → 0 < ‖c z‖ := fun z hz =>
    (by positivity : (0 : ℝ) ≤ 16 * d * ε).trans_lt (hcn z hz)
  obtain ⟨z, z', hz, hz', hlt⟩ := exists_lt_sum_mul_sub hd hm hy
    (fun z z' hz hz' hne => one_div_le_norm_sub hd hN ht hε hz hz' hne)
    (a := fun z => ‖c z‖⁻¹ • c z) fun z hz => by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hc0 z hz).ne']
  have hsum : ∑ l, (‖c z‖⁻¹ • c z) l * (y z' l - y z l) =
      ‖c z‖⁻¹ * (g z (i z) (y z' - y z) + g' z (i z) (y z' - y z)) := by
    rw [apply_eq_sum_single (g z (i z)), apply_eq_sum_single (g' z (i z)),
      ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Pi.smul_apply, hc, Pi.sub_apply, smul_eq_mul]
    ring
  have hle := apply_sub_le ht ht' hz hz' (hg z (i z) (y z')) (hg' z (i z) (y z'))
  have h4 : ‖c z‖⁻¹ * (g z (i z) (y z' - y z) + g' z (i z) (y z' - y z)) ≤ ‖c z‖⁻¹ * (4 * ε) :=
    mul_le_mul_of_nonneg_left (by linarith [hle.1, hle.2]) (inv_nonneg.2 (norm_nonneg _))
  rw [hsum] at hlt
  have h5 := hlt.trans_le h4
  rw [inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (hc0 z hz)] at h5
  linarith [hcn z hz]

/-- The coordinates of the clock are nearly linear functionals of its points. -/
private theorem exists_linearMap_abs_sub_le (hd : 0 < d)
    (hm : 2 * d * (17 * d ^ 3) ^ (d - 1) < m)
    (hN : ∀ x, N x ≤ d * ‖x‖) (hy0 : y 0 = 0) (hy : ∀ z, (∀ i, z i ≤ m) → ‖y z‖ ≤ 2 * d * m)
    (ht : ∀ z, (∀ i, z i ≤ m) → ∀ i, |N (y z - t i) - N (t i) - z i| ≤ ε)
    (ht' : ∀ z, (∀ i, z i ≤ m) → ∀ i, |N (y z - t' i) - N (t' i) + z i| ≤ ε)
    (hε : ε ≤ 1 / 4) :
    ∃ g : Fin d → (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ z, (∀ i, z i ≤ m) →
      ∀ i, |g i (y z) - z i| ≤ (64 * d ^ 3 * m + 4) * ε := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (ht 0 (fun _ => Nat.zero_le _) ⟨0, hd⟩)
  choose g hsub using fun (z : Fin d → ℕ) i => exists_subgradient N (t i) (y z)
  choose g' hsub' using fun (z : Fin d → ℕ) i => exists_subgradient N (t' i) (y z)
  obtain ⟨z₀, hz₀, hgood⟩ := exists_abs_add_le hd hm hN hy ht ht' hε hsub hsub'
  -- at the good point the supporting functionals are affine up to a multiple of `ε`
  have key : ∀ u, (∀ i, u i ≤ m) → ∀ i,
      -((64 * d ^ 3 * m + 2) * ε) ≤ g z₀ i (y u - y z₀) - (u i - z₀ i) ∧
        g z₀ i (y u - y z₀) - (u i - z₀ i) ≤ 2 * ε := fun u hu i => by
    have hle := apply_sub_le ht ht' hz₀ hu (hsub z₀ i (y u)) (hsub' z₀ i (y u))
    have hsum : |g z₀ i (y u - y z₀) + g' z₀ i (y u - y z₀)| ≤ 64 * d ^ 3 * m * ε := by
      rw [apply_eq_sum_single (g z₀ i), apply_eq_sum_single (g' z₀ i), ← sum_add_distrib]
      simp only [← add_mul]
      calc |∑ k, (g z₀ i (Pi.single k 1) + g' z₀ i (Pi.single k 1)) * (y u - y z₀) k|
          ≤ ∑ _k : Fin d, 16 * d * ε * (4 * d * m) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            refine mul_le_mul (hgood i k) ?_ (abs_nonneg _) (by positivity)
            rw [← Real.norm_eq_abs]
            refine (norm_le_pi_norm _ k).trans ((norm_sub_le _ _).trans ?_)
            linarith [hy u hu, hy z₀ hz₀]
        _ = 64 * d ^ 3 * m * ε := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h1 := (abs_le.1 hsum).1
    constructor <;> linarith [hle.1, hle.2]
  refine ⟨g z₀, fun u hu i => ?_⟩
  have h1 := key u hu i
  have h2 := key 0 (fun _ => Nat.zero_le _) i
  rw [map_sub] at h1 h2
  rw [hy0, map_zero, Pi.zero_apply, Nat.cast_zero] at h2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Rigidity of a clock.** Let `N` be a seminorm on `ℝ ^ d` with `N x ≤ d * ‖x‖`, and let the
points `y z`, `z ∈ {0, …, m} ^ d`, lie in the cube of radius `2 * d * m`, with `y 0 = 0` and
`m > 2 * d * (17 * d ^ 3) ^ (d - 1)`. If the sensors `t i` and `t' i` read the coordinate `z i` and
its negative up to `ε`, then `y z` is `∑ j, z j • y (e j)` up to an explicit multiple of `ε`. -/
theorem norm_clock_sub_sum_le (hm : 2 * d * (17 * d ^ 3) ^ (d - 1) < m)
    (hN : ∀ x, N x ≤ d * ‖x‖) (hy0 : y 0 = 0) (hy : ∀ z, (∀ i, z i ≤ m) → ‖y z‖ ≤ 2 * d * m)
    (ht : ∀ z, (∀ i, z i ≤ m) → ∀ i, |N (y z - t i) - N (t i) - z i| ≤ ε)
    (ht' : ∀ z, (∀ i, z i ≤ m) → ∀ i, |N (y z - t' i) - N (t' i) + z i| ≤ ε)
    {z : Fin d → ℕ} (hz : ∀ i, z i ≤ m) :
    ‖y z - ∑ j, (z j : ℝ) • y (Pi.single j 1)‖ ≤
      16 * d ^ 2 * m * (16 * d ^ 3 * m + 1) * (1 + ∑ j, (z j : ℝ)) * ε := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim (y z) 0]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (ht 0 (fun _ => Nat.zero_le _) ⟨0, hd⟩)
  have hone : ∀ j i, (Pi.single j 1 : Fin d → ℕ) i ≤ m := fun j i => by
    rw [Pi.single_apply]
    split_ifs <;> omega
  have hE : 0 ≤ (64 * d ^ 3 * m + 4) * ε := by positivity
  have hz0 : 0 ≤ 1 + ∑ j, (z j : ℝ) :=
    add_nonneg zero_le_one (sum_nonneg fun j _ => Nat.cast_nonneg _)
  rcases le_or_gt (d * ((64 * d ^ 3 * m + 4) * ε)) (1 / 2) with h | h
  · have hε : ε ≤ 1 / 4 := by
      have h1 := le_mul_of_one_le_left hE hd1
      have h2 : 0 ≤ 64 * (d : ℝ) ^ 3 * m * ε := by positivity
      linarith
    obtain ⟨g, hg⟩ := exists_linearMap_abs_sub_le hd hm hN hy0 hy ht ht' hε
    have hg1 : ∀ i j, |g i (y (Pi.single j 1)) - Pi.single (M := fun _ => ℝ) j 1 i| ≤
        (64 * d ^ 3 * m + 4) * ε := fun i j => by
      have := hg _ (hone j) i
      rwa [show (((Pi.single j 1 : Fin d → ℕ) i : ℕ) : ℝ) = Pi.single (M := fun _ => ℝ) j 1 i by
        rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp] at this
    refine (norm_le_of_abs_dual_le h (fun j => hy _ (hone j)) hg1
      (r := (1 + ∑ j, (z j : ℝ)) * ((64 * d ^ 3 * m + 4) * ε)) (mul_nonneg hz0 hE)
      fun i => ?_).trans_eq (by ring)
    have hsum : g i (y z - ∑ j, (z j : ℝ) • y (Pi.single j 1)) = g i (y z) - z i -
        ∑ j, (z j : ℝ) * (g i (y (Pi.single j 1)) - Pi.single (M := fun _ => ℝ) j 1 i) := by
      simp [mul_sub, sum_sub_distrib, Pi.single_apply]
    rw [hsum, add_mul, one_mul, sum_mul]
    refine (abs_sub _ _).trans (add_le_add (hg z hz i) ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hg1 i j) (Nat.cast_nonneg _)
  · -- for large `ε` the bound on the points is enough
    have h1 : ‖y z - ∑ j, (z j : ℝ) • y (Pi.single j 1)‖ ≤
        (1 + ∑ j, (z j : ℝ)) * (2 * d * m) := by
      rw [add_mul, one_mul, sum_mul]
      refine (norm_sub_le _ _).trans (add_le_add (hy z hz) ((norm_sum_le _ _).trans
        (sum_le_sum fun j _ => ?_)))
      rw [norm_smul, Real.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hy _ (hone j)) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (1 + ∑ j, (z j : ℝ)) * (2 * d * m) := mul_nonneg hz0 (by positivity)
    calc _ ≤ (1 + ∑ j, (z j : ℝ)) * (2 * d * m) * 1 := by rwa [mul_one]
      _ ≤ (1 + ∑ j, (z j : ℝ)) * (2 * d * m) * (2 * (d * ((64 * d ^ 3 * m + 4) * ε))) :=
          mul_le_mul_of_nonneg_left (by linarith) h2
      _ = _ := by ring

/-- The constant of the doubling defect of a clock, see `abs_clock_two_sub_two_mul_le`. -/
def clockConst (d m : ℕ) : ℕ := 48 * d ^ 3 * m * (16 * d ^ 3 * m + 1)

/-- **Doubling in a clock.** In a clock with readings exact up to `ε`, the seminorm doubles from
`y (e j)` to `y (2 • e j)` up to `clockConst d m * ε`. -/
theorem abs_clock_two_sub_two_mul_le (hm : 2 * d * (17 * d ^ 3) ^ (d - 1) < m)
    (hN : ∀ x, N x ≤ d * ‖x‖) (hy0 : y 0 = 0) (hy : ∀ z, (∀ i, z i ≤ m) → ‖y z‖ ≤ 2 * d * m)
    (ht : ∀ z, (∀ i, z i ≤ m) → ∀ i, |N (y z - t i) - N (t i) - z i| ≤ ε)
    (ht' : ∀ z, (∀ i, z i ≤ m) → ∀ i, |N (y z - t' i) - N (t' i) + z i| ≤ ε) (j : Fin d) :
    |N (y (Pi.single j 2)) - 2 * N (y (Pi.single j 1))| ≤ clockConst d m * ε := by
  have hm2 : 2 ≤ m := by
    have hd := j.pos
    have : 0 < d * (17 * d ^ 3) ^ (d - 1) := by positivity
    linarith
  have h := norm_clock_sub_sum_le hm hN hy0 hy ht ht' (z := Pi.single j 2) fun i => by
    rw [Pi.single_apply]
    split_ifs <;> omega
  have hs : ∑ i, (((Pi.single j 2 : Fin d → ℕ) i : ℕ) : ℝ) = 2 := by
    simp [Pi.single_apply]
  have hs' : ∑ i, (((Pi.single j 2 : Fin d → ℕ) i : ℕ) : ℝ) • y (Pi.single i 1) =
      (2 : ℝ) • y (Pi.single j 1) := by
    simp [Pi.single_apply]
  rw [hs, hs'] at h
  have h2 : 2 * N (y (Pi.single j 1)) = N ((2 : ℝ) • y (Pi.single j 1)) := by
    rw [map_smul_eq_mul, Real.norm_ofNat]
  rw [h2]
  refine (abs_sub_map_le_sub N _ _).trans ((hN _).trans ?_)
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)).trans_eq ?_
  rw [clockConst]
  push_cast
  ring

end Clock

end Percolation
