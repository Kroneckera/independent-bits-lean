/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.ThreePoint.Laws.GraphCubic
public import Percolation.ThreePoint.RootCovariance.Basic

/-!
# Small bond networks on three terminals

Outline: `GUIDE.md` §7.7. Sources: `three-point-region-star-built-connection-superunit-caps`,
identities (1)–(7), (11), (14); `percolation-k3-nonsemialgebraic-entropy-envelope`, Proof §5.

Write `o = μ ⊥`, `xᵢ = μ (alone i)`, `s = μ ⊤`, `Iᵢ = o + xᵢ` and `P_{jk} = s + xᵢ` for a law `μ` of
total mass one on three terminals.

* `mem_boundedBondLaws_zero_two`: **faces**. A law in `bondClosure (Fin 3)` with a zero mass is the
  law of two edges at one terminal. If `xᵢ = 0`, the root covariance at `i` vanishes by the root
  covariance inequality `v ^ 2 ≤ 3 p q δ` (`Network.bernCov_sq_le_three_mul`); if `o = 0` or
  `s = 0`, two masses `xᵢ` vanish by `x₀ x₁ + x₀ x₂ + x₁ x₂ ≤ o s`.
* `mem_boundedBondLaws_three_six`: **six edges suffice**. A law in `bondClosure (Fin 3)` with
  `o ^ 2 ≤ ∏ Iᵢ` or `s ^ 2 ≤ ∏ P_{jk}` is the law of a bond network with three hidden vertices and
  six edges. If `s ^ 2 < ∏ P_{jk}`, scale the connection coordinates `s ↦ κ ^ 3 s`,
  `P_{jk} ↦ κ ^ 2 P_{jk}` with `κ ≥ 1` up to a `κ` at which the scaled masses satisfy
  `o ^ 2 = ∏ Iᵢ` (`exists_scale`); there all masses are positive, so the scaled law is a triangle,
  and three pendant edges of probability `1 / κ`
  return to `μ` (`eq_lawThin_triangleLaw`). If `o ^ 2 < ∏ Iᵢ`, the same scalar lemma with `o` and
  `s` exchanged gives a star, joined with a triangle of three edges of probability `1 - 1 / κ`
  (`eq_lawJoin_starLaw_triangleLaw`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions
open PosetLaws

namespace Percolation

/-! ### Faces -/

section Faces

/-- **The root covariance inequality on the closed law space**, from the inequality for bond
networks. -/
theorem rootCov_sq_le_of_mem_bondClosure {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rootCov μ i j k ^ 2 ≤ 3 * connProb μ i j * connProb μ i k * μ (alone i) := by
  refine bondClosure_subset_of_forall_termLaw_mem (S := {μ : Setoid (Fin 3) → ℝ |
      rootCov μ i j k ^ 2 ≤ 3 * connProb μ i j * connProb μ i k * μ (alone i)})
    (isClosed_le ((continuous_rootCov i j k).pow 2) (((continuous_const.mul
      (continuous_connProb i j)).mul (continuous_connProb i k)).mul (continuous_apply _)))
    (fun n m G p hG hp => ?_) hμ
  rw [Set.mem_ofPred_eq, rootCov_termLaw _ _ _ hij hik hjk, termLaw_alone _ _ _ hij hik hjk,
    connProb_termLaw, connProb_termLaw]
  exact G.bernCov_sq_le_three_mul hG hp _ _ _

/-- **Laws on the boundary of the simplex**: a law in `bondClosure (Fin 3)` that gives mass zero to
some partition is the law of two edges between the terminals. -/
theorem mem_boundedBondLaws_zero_two {μ : Setoid (Fin 3) → ℝ}
    (hμ : μ ∈ bondClosure (Fin 3)) (h : ∃ π, μ π = 0) : μ ∈ boundedBondLaws (Fin 3) 0 2 := by
  have hc := bondClosure_subset_cubicRegion hμ
  obtain ⟨π, hπ⟩ := h
  rcases setoid_fin_three_cases π with rfl | rfl | ⟨i, rfl⟩
  · obtain ⟨i, j, k, hij, hik, hjk, hi, hv⟩ :=
      exists_alone_eq_zero_of_bot_mul_top_eq_zero hc (by rw [hπ, zero_mul])
    exact mem_boundedBondLaws_of_alone_eq_zero hc hij hik hjk hi hv
  · obtain ⟨i, j, k, hij, hik, hjk, hi, hv⟩ :=
      exists_alone_eq_zero_of_bot_mul_top_eq_zero hc (by rw [hπ, mul_zero])
    exact mem_boundedBondLaws_of_alone_eq_zero hc hij hik hjk hi hv
  · have key : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
    obtain ⟨j, k, hij, hik, hjk⟩ := key i
    have hv : rootCov μ i j k = 0 := by
      have h := rootCov_sq_le_of_mem_bondClosure hμ hij hik hjk
      rw [hπ, mul_zero] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
    exact mem_boundedBondLaws_of_alone_eq_zero hc hij hik hjk hπ hv

end Faces

/-! ### Six edges -/

section SixEdges

/-- If nonnegative masses `a`, `xᵢ` and `b > 0` add up to one, satisfy
`x₀ x₁ + x₀ x₂ + x₁ x₂ ≤ a b` and `b ^ 2 < ∏ (b + xᵢ)`, then all masses are positive. -/
theorem pos_of_sq_lt_prod {a b : ℝ} {x : Fin 3 → ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hx : ∀ i, 0 ≤ x i) (hsum : a + ∑ i, x i + b = 1)
    (hQ : x 0 * x 1 + x 0 * x 2 + x 1 * x 2 ≤ a * b) (hb2 : b ^ 2 < ∏ i, (b + x i)) :
    0 < a ∧ ∀ i, 0 < x i := by
  have hid := sq_sub_prod_eq_of_sum_eq_one (a := b) (b := a) (x := x) (by linarith)
  have h3 : 0 < x 0 * x 1 * x 2 := by
    have : 0 ≤ b * (b * a - (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)) :=
      mul_nonneg hb.le (by linarith)
    linarith
  have hne : ∏ i, x i ≠ 0 := by
    rw [Fin.prod_univ_three]
    exact h3.ne'
  have hxi : ∀ i, 0 < x i := fun i =>
    (hx i).lt_of_ne (Ne.symm (Finset.prod_ne_zero_iff.1 hne i (Finset.mem_univ i)))
  refine ⟨ha.lt_of_ne fun h => ?_, hxi⟩
  rw [← h, zero_mul] at hQ
  nlinarith [mul_pos (hxi 0) (hxi 1), mul_pos (hxi 0) (hxi 2), mul_pos (hxi 1) (hxi 2)]

/-- **The scalar lemma.** Let `a, b > 0` and `xᵢ > 0` add up to one, with `b ^ 2 < ∏ (b + xᵢ)` and
`∏ (a + xᵢ) ≤ a ^ 2`. Scaling `b ↦ κ ^ 3 b` and `b + xᵢ ↦ κ ^ 2 (b + xᵢ)` with some `κ ≥ 1`, and
`a` so that the total stays one, gives positive numbers `a'`, `x'ᵢ` with `∏ (a' + x'ᵢ) = a' ^ 2`.
Take the first zero of the least of `a'`, `x'ᵢ`, `a' b' - ∑ x'ᵢ x'ⱼ` and `a' ^ 2 - ∏ (a' + x'ᵢ)`
between `κ = 1` and the scale at which `x'₀` vanishes: there only the last can vanish. -/
theorem exists_scale {a b : ℝ} {x : Fin 3 → ℝ} (ha : 0 < a) (hb : 0 < b) (hx : ∀ i, 0 < x i)
    (hsum : a + ∑ i, x i + b = 1) (hb2 : b ^ 2 < ∏ i, (b + x i))
    (ha2 : ∏ i, (a + x i) ≤ a ^ 2) :
    ∃ (κ a' : ℝ) (x' : Fin 3 → ℝ), 1 ≤ κ ∧ 0 < a' ∧ (∀ i, 0 < x' i) ∧
      (∀ i, x' i = κ ^ 2 * (b + x i) - κ ^ 3 * b) ∧ a' + ∑ i, x' i + κ ^ 3 * b = 1 ∧
      ∏ i, (a' + x' i) = a' ^ 2 := by
  -- the scaled masses, and the least of the quantities that must stay nonnegative
  let X (κ : ℝ) (i : Fin 3) : ℝ := κ ^ 2 * (b + x i) - κ ^ 3 * b
  let A (κ : ℝ) : ℝ := 1 - ∑ i, X κ i - κ ^ 3 * b
  let Q (κ : ℝ) : ℝ := A κ * (κ ^ 3 * b) - (X κ 0 * X κ 1 + X κ 0 * X κ 2 + X κ 1 * X κ 2)
  let F (κ : ℝ) : ℝ := A κ ^ 2 - ∏ i, (A κ + X κ i)
  let g (κ : ℝ) : ℝ := min (min (A κ) (Q κ)) (min (min (X κ 0) (X κ 1)) (min (X κ 2) (F κ)))
  have hcX (i : Fin 3) : Continuous fun κ => X κ i := by fun_prop
  have hcA : Continuous A :=
    (continuous_const.sub (continuous_finsetSum _ fun i _ => hcX i)).sub (by fun_prop)
  have hcQ : Continuous Q := (hcA.mul (by fun_prop)).sub
    ((((hcX 0).mul (hcX 1)).add ((hcX 0).mul (hcX 2))).add ((hcX 1).mul (hcX 2)))
  have hcF : Continuous F :=
    (hcA.pow 2).sub (continuous_finsetProd _ fun i _ => hcA.add (hcX i))
  have hg : Continuous g := (hcA.min hcQ).min (((hcX 0).min (hcX 1)).min ((hcX 2).min hcF))
  have hsumκ (κ : ℝ) : A κ + ∑ i, X κ i + κ ^ 3 * b = 1 := by ring
  have hF (κ : ℝ) : F κ = A κ * Q κ - X κ 0 * X κ 1 * X κ 2 :=
    sq_sub_prod_eq_of_sum_eq_one (hsumκ κ)
  -- at `κ = 1` the quantities are those of the given masses
  have hX1 : X 1 = x := funext fun i => by simp [X]
  have hA1 : A 1 = a := by simp only [A, hX1, one_pow, one_mul]; linarith
  have hg1 : 0 ≤ g 1 := by
    have h := hF 1
    simp only [F, hA1, hX1] at h
    have hQ : 0 < Q 1 := by
      have h3 : 0 < x 0 * x 1 * x 2 := mul_pos (mul_pos (hx 0) (hx 1)) (hx 2)
      exact pos_of_mul_pos_right (a := a) (by linarith) ha.le
    simp only [g, F, hA1, hX1, le_min_iff]
    exact ⟨⟨ha.le, hQ.le⟩, ⟨(hx 0).le, (hx 1).le⟩, (hx 2).le, sub_nonneg.2 ha2⟩
  -- at `κ = (b + x 0) / b` the mass `X κ 0` vanishes
  set K := (b + x 0) / b with hK
  have hK1 : 1 ≤ K := (one_le_div hb).2 (by linarith [hx 0])
  have hgK : g K ≤ 0 := by
    have : X K 0 = 0 := by
      simp only [X, hK]
      field_simp
      ring
    exact (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans this.le))
  obtain ⟨κ, ⟨hκ1, -⟩, hgκ⟩ := intermediate_value_Icc' hK1 hg.continuousOn ⟨hgK, hg1⟩
  have h0 : 0 ≤ g κ := hgκ.ge
  simp only [g, le_min_iff] at h0
  obtain ⟨⟨hA0, hQ0⟩, ⟨hX0, hX1'⟩, hX2, hF0⟩ := h0
  -- the cubic of `κ ^ 3 b` stays negative, so all scaled masses are positive
  have hb2κ : (κ ^ 3 * b) ^ 2 < ∏ i, (κ ^ 3 * b + X κ i) := by
    have hprod : ∏ i, (κ ^ 3 * b + X κ i) = κ ^ 6 * ∏ i, (b + x i) := by
      simp only [Fin.prod_univ_three, X]
      ring
    rw [hprod, mul_pow, ← pow_mul]
    exact mul_lt_mul_of_pos_left hb2 (by positivity)
  have hX : ∀ i, 0 ≤ X κ i := by
    intro i
    fin_cases i
    exacts [hX0, hX1', hX2]
  obtain ⟨hA, hXp⟩ := pos_of_sq_lt_prod (by positivity) hA0 hX (by linarith [hsumκ κ])
    (by linarith [hQ0]) hb2κ
  -- and the remaining quantity `F` vanishes
  have hFz : F κ = 0 := by
    refine hF0.antisymm' (not_lt.1 fun hFp => ?_)
    have h3 : 0 < X κ 0 * X κ 1 * X κ 2 := mul_pos (mul_pos (hXp 0) (hXp 1)) (hXp 2)
    have hQ : 0 < Q κ := pos_of_mul_pos_right (a := A κ) (by linarith [hF κ]) hA.le
    have : 0 < g κ := lt_min (lt_min hA hQ) (lt_min (lt_min (hXp 0) (hXp 1)) (lt_min (hXp 2) hFp))
    exact this.ne' hgκ
  exact ⟨κ, A κ, X κ, hκ1, hA, hXp, fun _ => rfl, hsumκ κ, by linarith [show F κ = 0 from hFz]⟩

/-- **A triangle with three pendant edges.** If the masses `o' > 0`, `x'ᵢ ≥ 0`, `κ ^ 3 μ ⊤` add up
to one, satisfy `∏ (o' + x'ᵢ) = o' ^ 2`, and `x'ᵢ + κ ^ 3 μ ⊤ = κ ^ 2 (μ ⊤ + μ (alone i))`, then `μ`
is the law of the triangle with `rᵢ = x'ᵢ / (o' + x'ᵢ)` whose terminals are moved to the ends of
three edges of probability `1 / κ`. -/
theorem eq_lawThin_triangleLaw {μ : Setoid (Fin 3) → ℝ} (hsum : ∑ π, μ π = 1) {κ o' : ℝ}
    {x' : Fin 3 → ℝ} (hκ : 0 < κ) (ho' : 0 < o') (hx' : ∀ i, 0 ≤ x' i)
    (hm : ∏ i, (o' + x' i) = o' ^ 2) (hsum' : o' + ∑ i, x' i + κ ^ 3 * μ ⊤ = 1)
    (hx'eq : ∀ i, x' i = κ ^ 2 * (μ ⊤ + μ (alone i)) - κ ^ 3 * μ ⊤) :
    μ = lawThin 0 κ⁻¹
      (lawThin 1 κ⁻¹ (lawThin 2 κ⁻¹ (triangleLaw fun i => x' i / (o' + x' i)))) := by
  obtain ⟨hbot, hiso⟩ := triangleLaw_coords ho' hx' (m := 1) (by rw [mul_one]; exact hm)
  have hτsum := sum_triangleLaw (fun i => x' i / (o' + x' i))
  set tr := triangleLaw (fun i => x' i / (o' + x' i))
  have hτa : ∀ i, tr (alone i) = x' i := fun i => by
    linarith [hiso i, isolProb_fin_three tr i]
  have hτs : ∑ i, tr (alone i) = ∑ i, x' i := Finset.sum_congr rfl fun i _ => hτa i
  have hτt : tr ⊤ = κ ^ 3 * μ ⊤ := by linarith [sum_setoid_fin_three tr]
  have hT : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      connProb tr i j = κ ^ 2 * (μ ⊤ + μ (alone k)) := fun i j k hij hik hjk => by
    rw [connProb_fin_three tr hij hik hjk, hτt, hτa k, hx'eq k]
    ring
  have hk2 : κ⁻¹ ^ 2 * κ ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hκ.ne', one_pow]
  have hk3 : κ⁻¹ ^ 3 * κ ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hκ.ne', one_pow]
  refine eq_of_connProb (hsum.trans ?_) ?_ ?_ ?_ ?_
  · simp only [sum_lawThin, hτsum]
  · simp only [lawThin_apply_top, hτt]
    linear_combination (-μ ⊤) * hk3
  · simp (disch := decide) only [connProb_lawThin_left, connProb_lawThin_right,
      connProb_lawThin_of_ne]
    rw [connProb_fin_three μ (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 2), hT 0 1 2 (by decide) (by decide) (by decide)]
    linear_combination (-(μ ⊤ + μ (alone 2))) * hk2
  · simp (disch := decide) only [connProb_lawThin_left, connProb_lawThin_right,
      connProb_lawThin_of_ne]
    rw [connProb_fin_three μ (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (2 : Fin 3) ≠ 1), hT 0 2 1 (by decide) (by decide) (by decide)]
    linear_combination (-(μ ⊤ + μ (alone 1))) * hk2
  · simp (disch := decide) only [connProb_lawThin_left, connProb_lawThin_right,
      connProb_lawThin_of_ne]
    rw [connProb_fin_three μ (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 0), hT 1 2 0 (by decide) (by decide) (by decide)]
    linear_combination (-(μ ⊤ + μ (alone 0))) * hk2

/-- **A star joined with a triangle.** If the masses `s' > 0`, `x'ᵢ ≥ 0`, `κ ^ 3 μ ⊥` add up to one,
satisfy `∏ (s' + x'ᵢ) = s' ^ 2`, and `x'ᵢ + κ ^ 3 μ ⊥ = κ ^ 2 (μ ⊥ + μ (alone i))`, then `μ` is the
law of the star with `tᵢ = s' / (s' + x'ᵢ)` joined with the triangle of three edges of probability
`1 - 1 / κ`. -/
theorem eq_lawJoin_starLaw_triangleLaw {μ : Setoid (Fin 3) → ℝ} (hsum : ∑ π, μ π = 1)
    {κ s' : ℝ} {x' : Fin 3 → ℝ} (hκ : 0 < κ) (hs' : 0 < s') (hx' : ∀ i, 0 ≤ x' i)
    (hm : ∏ i, (s' + x' i) = s' ^ 2) (hsum' : s' + ∑ i, x' i + κ ^ 3 * μ ⊥ = 1)
    (hx'eq : ∀ i, x' i = κ ^ 2 * (μ ⊥ + μ (alone i)) - κ ^ 3 * μ ⊥) :
    μ = lawJoin (starLaw fun i => s' / (s' + x' i)) (triangleLaw fun _ => 1 - κ⁻¹) := by
  obtain ⟨hσt, hσ01, hσ02, hσ12⟩ :=
    starLaw_coords hs' hx' (m := 1) (by rw [mul_one]; exact hm)
  have hσsum := sum_starLaw (fun i => s' / (s' + x' i))
  have hτsum := sum_triangleLaw (fun _ => 1 - κ⁻¹)
  set S := starLaw (fun i => s' / (s' + x' i))
  simp only [div_one] at hσt hσ01 hσ02 hσ12
  have hA : ∀ i : Fin 3, S (alone i) = x' i := by
    have key : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    intro i
    rcases key i with rfl | rfl | rfl
    · linarith [connProb_fin_three S (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)]
    · linarith [connProb_fin_three S (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)]
    · linarith [connProb_fin_three S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)]
  have hSb : S ⊥ = κ ^ 3 * μ ⊥ := by
    linarith [bot_eq_connProb (μ := S), Fin.sum_univ_three x']
  have hτb : triangleLaw (fun _ => 1 - κ⁻¹) ⊥ = κ⁻¹ * κ⁻¹ * κ⁻¹ := by
    simp only [triangleLaw_bot, sub_sub_cancel, Fin.prod_univ_three]
  have hτi : ∀ i, isolProb (triangleLaw fun _ => 1 - κ⁻¹) i = κ⁻¹ ^ 2 := by
    intro i
    have h := isolProb_triangleLaw_mul (fun _ => 1 - κ⁻¹) i
    simp only [sub_sub_cancel, hτb] at h
    exact mul_right_cancel₀ (inv_ne_zero hκ.ne') (h.trans (by ring))
  have hk1 : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ.ne'
  have hk2 : κ⁻¹ ^ 2 * κ ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hκ.ne', one_pow]
  have hL : lawJoin S (triangleLaw fun _ => 1 - κ⁻¹) ⊥ = μ ⊥ := by
    rw [lawJoin_apply_bot, hSb, hτb]
    linear_combination (μ ⊥ * ((κ * κ⁻¹) ^ 2 + κ * κ⁻¹ + 1)) * hk1
  have hLI : ∀ i, isolProb (lawJoin S (triangleLaw fun _ => 1 - κ⁻¹)) i = isolProb μ i := by
    intro i
    rw [isolProb_lawJoin, hτi i, isolProb_fin_three S i, hSb, hA i, hx'eq i,
      isolProb_fin_three μ i]
    linear_combination (μ ⊥ + μ (alone i)) * hk2
  exact eq_of_isolProb (by rw [sum_lawJoin, hσsum, hτsum, hsum, one_mul]) hL.symm
    (fun i => (hLI i).symm)

/-- **Six edges suffice**: every law in `bondClosure (Fin 3)` with `(μ ⊥) ^ 2 ≤ I₀ I₁ I₂` or
`(μ ⊤) ^ 2 ≤ P₀₁ P₀₂ P₁₂` is the law of a bond network with three hidden vertices and six edges. -/
theorem mem_boundedBondLaws_three_six {μ : Setoid (Fin 3) → ℝ} (hμ : μ ∈ bondClosure (Fin 3))
    (h : μ ⊥ ^ 2 ≤ isolProb μ 0 * isolProb μ 1 * isolProb μ 2 ∨
      μ ⊤ ^ 2 ≤ connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2) :
    μ ∈ boundedBondLaws (Fin 3) 3 6 := by
  by_cases h0 : ∃ π, μ π = 0
  · exact boundedBondLaws_mono (by norm_num) (by norm_num) (mem_boundedBondLaws_zero_two hμ h0)
  simp only [not_exists] at h0
  have hc := bondClosure_subset_cubicRegion hμ
  have hsum : ∑ π, μ π = 1 := (mem_cubicRegion_iff.1 hc).2.1
  obtain ⟨hbot, htop, hx, hsum5, -, -⟩ := mem_cubicRegion_iff_coords.1 hc
  have ho : 0 < μ ⊥ := hbot.lt_of_ne (Ne.symm (h0 ⊥))
  have hs : 0 < μ ⊤ := htop.lt_of_ne (Ne.symm (h0 ⊤))
  have hxp : ∀ i, 0 < μ (alone i) := fun i => (hx i).lt_of_ne (Ne.symm (h0 _))
  have hgc := isolProb_prod_le_or_connProb_prod_le hc
  have hI : isolProb μ 0 * isolProb μ 1 * isolProb μ 2 = ∏ i, (μ ⊥ + μ (alone i)) := by
    rw [Fin.prod_univ_three, isolProb_fin_three, isolProb_fin_three, isolProb_fin_three]
  have hP : connProb μ 0 1 * connProb μ 0 2 * connProb μ 1 2 = ∏ i, (μ ⊤ + μ (alone i)) := by
    rw [Fin.prod_univ_three, connProb_fin_three μ (by decide : (0 : Fin 3) ≠ 1) (by decide)
      (by decide : (1 : Fin 3) ≠ 2), connProb_fin_three μ (by decide : (0 : Fin 3) ≠ 2)
      (by decide) (by decide : (2 : Fin 3) ≠ 1), connProb_fin_three μ (by decide : (1 : Fin 3) ≠ 2)
      (by decide) (by decide : (2 : Fin 3) ≠ 0)]
    ring
  rw [hI, hP] at h hgc
  have hsum3 : μ ⊥ + ∑ i, μ (alone i) + μ ⊤ = 1 := by rw [Fin.sum_univ_three]; linarith
  -- a triangle with three pendant edges
  have htri : ∀ (κ o' : ℝ) (x' : Fin 3 → ℝ), 1 ≤ κ → 0 < o' → (∀ i, 0 < x' i) →
      (∀ i, x' i = κ ^ 2 * (μ ⊤ + μ (alone i)) - κ ^ 3 * μ ⊤) →
      o' + ∑ i, x' i + κ ^ 3 * μ ⊤ = 1 → ∏ i, (o' + x' i) = o' ^ 2 →
      μ ∈ boundedBondLaws (Fin 3) 3 6 := by
    intro κ o' x' hκ ho' hx' hx'eq hsum' hm
    have hq : κ⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ hκ⟩
    rw [eq_lawThin_triangleLaw hsum (by linarith) ho' (fun i => (hx' i).le) hm hsum' hx'eq]
    exact lawThin_mem_boundedBondLaws 0 hq <| lawThin_mem_boundedBondLaws 1 hq <|
      lawThin_mem_boundedBondLaws 2 hq <| triangleLaw_mem_boundedBondLaws fun i =>
        ⟨div_nonneg (hx' i).le (by linarith [hx' i]),
          div_le_one_of_le₀ (by linarith [hx' i]) (by linarith [hx' i])⟩
  -- a star joined with a triangle
  have hstar : ∀ (κ s' : ℝ) (x' : Fin 3 → ℝ), 1 ≤ κ → 0 < s' → (∀ i, 0 < x' i) →
      (∀ i, x' i = κ ^ 2 * (μ ⊥ + μ (alone i)) - κ ^ 3 * μ ⊥) →
      s' + ∑ i, x' i + κ ^ 3 * μ ⊥ = 1 → ∏ i, (s' + x' i) = s' ^ 2 →
      μ ∈ boundedBondLaws (Fin 3) 3 6 := by
    intro κ s' x' hκ hs' hx' hx'eq hsum' hm
    have hq : 1 - κ⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (inv_le_one_of_one_le₀ hκ), by linarith [inv_nonneg.2 (by linarith : 0 ≤ κ)]⟩
    rw [eq_lawJoin_starLaw_triangleLaw hsum (by linarith) hs' (fun i => (hx' i).le) hm hsum' hx'eq]
    exact boundedBondLaws_mono (by norm_num) le_rfl <| lawJoin_mem_boundedBondLaws
      (starLaw_mem_boundedBondLaws fun i => ⟨div_nonneg hs'.le (by linarith [hx' i]),
        div_le_one_of_le₀ (by linarith [hx' i]) (by linarith [hx' i])⟩)
      (triangleLaw_mem_boundedBondLaws fun _ => hq)
  rcases lt_or_ge (μ ⊤ ^ 2) (∏ i, (μ ⊤ + μ (alone i))) with hFs | hFs
  · obtain ⟨κ, o', x', hκ, ho', hx', hx'eq, hsum', hm⟩ :=
      exists_scale ho hs hxp hsum3 hFs (hgc.resolve_right (not_le.2 hFs))
    exact htri κ o' x' hκ ho' hx' hx'eq hsum' hm
  rcases lt_or_ge (μ ⊥ ^ 2) (∏ i, (μ ⊥ + μ (alone i))) with hFo | hFo
  · obtain ⟨κ, s', x', hκ, hs', hx', hx'eq, hsum', hm⟩ :=
      exists_scale hs ho hxp (by linarith) hFo (hgc.resolve_left (not_le.2 hFo))
    exact hstar κ s' x' hκ hs' hx' hx'eq hsum' hm
  rcases h with h | h
  · exact htri 1 (μ ⊥) (fun i => μ (alone i)) le_rfl ho hxp (fun i => by ring)
      (by rw [one_pow, one_mul]; linarith) (le_antisymm hFo h)
  · exact hstar 1 (μ ⊤) (fun i => μ (alone i)) le_rfl hs hxp (fun i => by ring)
      (by rw [one_pow, one_mul]; linarith) (le_antisymm hFs h)

end SixEdges

end Percolation
