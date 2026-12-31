/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Law.SameSideCorner

/-!
# Recovering the biases of a weak square

The indirect route around a square is a contraction in the largest coordinate difference.
This gives a uniform inverse estimate from just the four adjacent readings. The complementary
estimate for diagonal blocks is `weakSquare_diagBlock_le`. See `GUIDE.md` §10, pair probabilities.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-- The six pair probabilities of a square with three equal consecutive biases, as affine
functions of the fourth bias. No bounds on either real parameter are required. -/
theorem connProb_bondSquareLaw_three_eq (r t : ℝ) :
    let ν := bondSquareLaw ![r, r, r, t]
    let a := r + (1 - r) * r ^ 2 * t
    let b := r ^ 2 + r * (1 - r ^ 2) * t
    connProb ν 0 1 = a ∧ connProb ν 1 2 = a ∧ connProb ν 2 3 = a ∧
      connProb ν 0 2 = b ∧ connProb ν 1 3 = b ∧ connProb ν 0 3 = r ^ 3 + (1 - r ^ 3) * t := by
  let v : Fin 4 → ℝ := ![r, r, r, t]
  have adj := connProb_bondSquareLaw_adj v
  have opp := connProb_bondSquareLaw_diag v
  refine ⟨(adj 0).trans ?_, (adj 1).trans ?_, (adj 2).trans ?_, (opp 0).trans ?_,
    (opp 1).trans ?_, (connProb_comm _ _ _).trans ((adj 3).trans ?_)⟩
  all_goals simp only [v, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring

namespace BondPair

private theorem mul_error {a b c d A B D E : ℝ}
    (ha : |a| ≤ A) (hd : |d| ≤ B) (hac : |a - c| ≤ D) (hbd : |b - d| ≤ E) :
    |a * b - c * d| ≤ A * E + D * B := by
  rw [show a * b - c * d = a * (b - d) + (a - c) * d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hbd (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hac hd (abs_nonneg _) ((abs_nonneg _).trans hac))

private theorem detour_error {s r : Fin 4 → ℝ}
    (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) (1 / 8)) (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 8))
    {D : ℝ} (hD : ∀ i, |s i - r i| ≤ D) (i : Fin 4) :
    |(1 - s i) * s (i + 1) * s (i + 2) * s (i + 3) -
      (1 - r i) * r (i + 1) * r (i + 2) * r (i + 3)| ≤ D / 2 := by
  have h₀ : |1 - s i| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((hs i).2.trans (by norm_num)))]
    exact sub_le_self _ (hs i).1
  have h₁ (j) : |s j| ≤ 1 / 8 := (abs_of_nonneg (hs j).1).le.trans (hs j).2
  have h₂ (j) : |r j| ≤ 1 / 8 := (abs_of_nonneg (hr j).1).le.trans (hr j).2
  have h₃ : |1 - s i - (1 - r i)| ≤ D := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact hD i
  have h₄ : |(1 - s i) * s (i + 1)| ≤ 1 / 8 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₀).trans (h₁ _)
  have h₅ : |(1 - s i) * s (i + 1) * s (i + 2)| ≤ 1 / 8 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h₄.trans (by norm_num))).trans (h₁ _)
  have ha := mul_error h₀ (h₂ (i + 1)) h₃ (hD (i + 1))
  have hb := mul_error h₄ (h₂ (i + 2)) ha (hD (i + 2))
  refine (mul_error h₅ (h₂ (i + 3)) hb (hD (i + 3))).trans ?_
  linarith only [(abs_nonneg _).trans (hD i)]

/-- Four adjacent readings determine all four small biases with inverse Lipschitz constant two. -/
theorem bondSquareLaw_bias_dist_le {r r' : Fin 4 → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 8)) (hr' : ∀ i, r' i ∈ Set.Icc (0 : ℝ) (1 / 8))
    {ε : ℝ} (hε : ∀ i : Fin 4,
      |connProb (bondSquareLaw r') i (i + 1) - connProb (bondSquareLaw r) i (i + 1)| ≤ ε) :
    ∀ i : Fin 4, |r' i - r i| ≤ 2 * ε := by
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => |r' i - r i|) univ_nonempty
  have hmax (i) := hj i (mem_univ i)
  have h := hε j
  rw [connProb_bondSquareLaw_adj, connProb_bondSquareLaw_adj, add_sub_add_comm] at h
  have ht := abs_sub _ _ |>.trans (add_le_add h (detour_error hr' hr hmax j))
  rw [add_sub_cancel_right] at ht
  exact fun i => (hmax i).trans (by linarith only [ht])

/-- A bias is bounded above by the connection probability of the corresponding side. -/
theorem bias_le_connProb_bondSquareLaw {r : Fin 4 → ℝ} (hr : IsBias r) (i : Fin 4) :
    r i ≤ connProb (bondSquareLaw r) i (i + 1) := by
  rw [connProb_bondSquareLaw_adj]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr (hr i).2) (hr _).1) (hr _).1) (hr _).1)

/-- Every off-diagonal reading near the weak reference square is at most `1 / 8`. -/
theorem connProb_le_of_close_square {μ : Setoid (Fin 4) → ℝ} {r : Fin 4 → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 16)) {ε : ℝ} (hε : ε ≤ 1 / 32)
    (hc : ∀ i j, |connProb μ i j - connProb (bondSquareLaw r) i j| ≤ ε)
    {i j : Fin 4} (hij : i ≠ j) : connProb μ i j ≤ 1 / 8 := by
  linarith only [connProb_bondSquareLaw_le hr hij, (abs_le.mp (hc i j)).2, hε]

/-- Proximity to a weak square forces a second square into the inverse estimate's domain. -/
theorem bias_dist_le_of_close_square {r s : Fin 4 → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 16)) (hs : IsBias s) {ε : ℝ} (hε : ε ≤ 1 / 32)
    (hc : ∀ i j, |connProb (bondSquareLaw s) i j - connProb (bondSquareLaw r) i j| ≤ ε) :
    ∀ i, |s i - r i| ≤ 2 * ε := by
  refine bondSquareLaw_bias_dist_le (fun i => ⟨(hr i).1, (hr i).2.trans (by norm_num)⟩)
    (fun i => ⟨(hs i).1, (bias_le_connProb_bondSquareLaw hs i).trans ?_⟩) (fun i => hc i _)
  exact connProb_le_of_close_square hr hε hc (by fin_cases i <;> decide)

end BondPair

end Percolation
