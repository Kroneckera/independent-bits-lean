/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.LowerBound.AngularBound

/-!
# Growth of a tree by splitting its largest leaf

The powered norm bound controls every leaf test in the greedy tree.

See `GUIDE.md` §6.
-/

@[expose] public section

open Finset

namespace Percolation.Influence.LowerBound

open RecTree

/-- The powered norms expand under substitution, with uniform bounds on each branch. -/
theorem sum_hNorm_rpow_ge {a b : ℝ} (hab : FixedBox a b) {h : Fin 4 → ℝ} (hh : InCone h) :
    (100145 / 100000 : ℝ) * hNorm h ^ expQ0 ≤
      ∑ j : Fin 10, hNorm (mulMat h (tenCopyMat a b j)) ^ expQ0 ∧
    ∀ j : Fin 10, (2 / 100 : ℝ) * hNorm h ≤ hNorm (mulMat h (tenCopyMat a b j)) ∧
      hNorm (mulMat h (tenCopyMat a b j)) ≤ (55 / 100 : ℝ) * hNorm h := by
  have c0 : 0 ≤ h 0 ∧ h 0 ≤ h 3 := hh.1 0
  have c1 : 0 ≤ h 1 ∧ h 1 ≤ h 3 := hh.1 1
  have c2 : 0 ≤ h 2 ∧ h 2 ≤ h 3 := hh.1 2
  have hL0 : 0 ≤ LForm h := le_trans (le_trans c0.1 c0.2) (last_le_LForm hh)
  have hN3 : hNorm h ≤ 3 / 2 * LForm h :=
    le_trans (hNorm_le_three_halves_last hh)
      (mul_le_mul_of_nonneg_left (last_le_LForm hh) (by norm_num))
  have hLN : LForm h ≤ hNorm h := LForm_le_hNorm h
  have hNn : 0 ≤ hNorm h := hNorm_nonneg h
  refine ⟨?_, fun j => ?_⟩
  · rcases eq_or_lt_of_le hL0 with hL | hL
    · have hz : ∀ u : Fin 4, h u = 0 := by
        intro u
        have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
        have hle : h 3 ≤ LForm h := last_le_LForm hh
        rcases hu with rfl | rfl | rfl | rfl <;> linarith
      have hm : ∀ j : Fin 10, mulMat h (tenCopyMat a b j) = 0 := fun j => by
        funext v
        simp [mulMat, hz]
      have hN : hNorm h = 0 := by
        have hhz : h = 0 := funext hz
        rw [hhz]
        simp [hNorm, GForm, hInner, LForm, mean3, angPart]
      have hpow0 : (0 : ℝ) ^ expQ0 = 0 := Real.zero_rpow (by unfold expQ0; norm_num)
      have hterm : ∀ j : Fin 10, hNorm (mulMat h (tenCopyMat a b j)) ^ expQ0 = 0 := by
        intro j
        rw [hm j]
        have : hNorm (0 : Fin 4 → ℝ) = 0 := by
          simp [hNorm, GForm, hInner, LForm, mean3, angPart]
        rw [this, hpow0]
      rw [hN, hpow0, Finset.sum_congr rfl (fun j _ => hterm j)]
      simp
    · have hn : InCone ((LForm h)⁻¹ • h) := cone5_smul (inv_nonneg.2 hL0) hh
      have hL1 : LForm ((LForm h)⁻¹ • h) = 1 := by
        rw [LForm_smul, inv_mul_cancel₀ hL.ne']
      have key := sum_pow_norm_normalized hab hn hL1
      have hsc : h = LForm h • ((LForm h)⁻¹ • h) := by
        rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
      have hNh : hNorm h = LForm h * hNorm ((LForm h)⁻¹ • h) := by
        conv_lhs => rw [hsc]
        rw [hNorm_smul, abs_of_pos hL]
      have hT : ∀ j : Fin 10, hNorm (mulMat h (tenCopyMat a b j)) =
          LForm h * hNorm (mulMat ((LForm h)⁻¹ • h) (tenCopyMat a b j)) := by
        intro j
        conv_lhs => rw [hsc]
        rw [mulMat_smul, hNorm_smul, abs_of_pos hL]
      have hmulpow : ∀ x : ℝ, 0 ≤ x → (LForm h * x) ^ expQ0 = LForm h ^ expQ0 * x ^ expQ0 :=
        fun x hx => Real.mul_rpow hL.le hx
      have hsum_eq : ∑ j : Fin 10, hNorm (mulMat h (tenCopyMat a b j)) ^ expQ0 =
          LForm h ^ expQ0 * ∑ j : Fin 10, hNorm (mulMat ((LForm h)⁻¹ •
              h) (tenCopyMat a b j)) ^ expQ0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hT j, hmulpow _ (hNorm_nonneg _)]
      have hLp : 0 < LForm h ^ expQ0 := Real.rpow_pos_of_pos hL _
      rw [hsum_eq, hNh, hmulpow _ (hNorm_nonneg _)]
      have := mul_le_mul_of_nonneg_left key hLp.le
      linarith
  · constructor
    · have hlo := ((branch_bounds hab j) h hh).1
      have hLl := LForm_le_hNorm (mulMat h (tenCopyMat a b j))
      linarith
    · have hup := ((branch_bounds hab j) h hh).2
      have h1 := mul_le_mul_of_nonneg_right (AQ_le (copyRole j)) hL0
      linarith

/-- **Upgraded `Q`-norm inequality (9)** (`Q = 2500 / 1649`): `∑ j, |h H_j|^Q ≥ |h|^Q`. -/
theorem sum_hNorm_rpow_Q_ge {a b : ℝ} (hab : FixedBox a b) {h : Fin 4 → ℝ} (hh : InCone h) :
    hNorm h ^ expQ1 ≤ ∑ j : Fin 10, hNorm (mulMat h (tenCopyMat a b j)) ^ expQ1 := by
  -- Binomial degree-5 certificate: `(100145 / 100000)^1650 > 10`.
  have hpow10 : (10 : ℝ) ≤ (100145 / 100000 : ℝ) ^ (1650 : ℕ) := by
    have hbin : ∀ x : ℝ, 0 ≤ x →
        1 + 1650 * x + (1650 * 1649 / 2 : ℝ) * x ^ 2 +
          (1650 * 1649 * 1648 / 6 : ℝ) * x ^ 3 +
          (1650 * 1649 * 1648 * 1647 / 24 : ℝ) * x ^ 4 +
          (1650 * 1649 * 1648 * 1647 * 1646 / 120 : ℝ) * x ^ 5 ≤ (1 + x) ^ (1650 : ℕ) := by
      intro x hx
      rw [add_comm 1 x, add_pow]
      have hsub : range 6 ⊆ range 1651 := range_mono (show 6 ≤ 1651 by omega)
      have hle := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ =>
        x ^ i * 1 ^ (1650 - i) * ((1650 : ℕ).choose i : ℝ)) hsub fun i _ _ =>
        mul_nonneg (mul_nonneg (pow_nonneg hx i) (by norm_num)) (Nat.cast_nonneg _)
      have hsum : ∑ i ∈ range 6, x ^ i * 1 ^ (1650 - i) * ((1650 : ℕ).choose i : ℝ) =
          1 + 1650 * x + (1650 * 1649 / 2 : ℝ) * x ^ 2 +
            (1650 * 1649 * 1648 / 6 : ℝ) * x ^ 3 +
            (1650 * 1649 * 1648 * 1647 / 24 : ℝ) * x ^ 4 +
            (1650 * 1649 * 1648 * 1647 * 1646 / 120 : ℝ) * x ^ 5 := by
        simp only [sum_range_succ, sum_range_zero, one_pow, mul_one, pow_zero, pow_one,
          Nat.choose_zero_right, Nat.choose_one_right]
        rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial,
          Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]
        ring
      linarith
    have h1 := hbin (145 / 100000) (by norm_num)
    have hval : (10 : ℝ) ≤ 1 + 1650 * (145 / 100000 : ℝ) +
        (1650 * 1649 / 2 : ℝ) * (145 / 100000 : ℝ) ^ 2 +
        (1650 * 1649 * 1648 / 6 : ℝ) * (145 / 100000 : ℝ) ^ 3 +
        (1650 * 1649 * 1648 * 1647 / 24 : ℝ) * (145 / 100000 : ℝ) ^ 4 +
        (1650 * 1649 * 1648 * 1647 * 1646 / 120 : ℝ) * (145 / 100000 : ℝ) ^ 5 := by
      norm_num
    have h1eq : (1 + 145 / 100000 : ℝ) = 100145 / 100000 := by norm_num
    rw [h1eq] at h1
    exact hval.trans h1
  -- Power-mean inequality: `(∑_{j=1}^{10} x_j^q / 10)^{1/q} ≤ (∑_{j=1}^{10} x_j^Q / 10)^{1/Q}`.
  have hmain := (sum_hNorm_rpow_ge hab hh).1
  have hpm : (∑ j : Fin 10, hNorm (mulMat h (tenCopyMat a b j)) ^ expQ0) ^ (expQ1 / expQ0) ≤
      (10 : ℝ) ^ (expQ1 / expQ0 - 1) *
        ∑ j : Fin 10, hNorm (mulMat h (tenCopyMat a b j)) ^ expQ1 := by
    have hp : (1 : ℝ) ≤ expQ1 / expQ0 := by unfold expQ0 expQ1; norm_num
    have hj := Real.rpow_sum_le_const_mul_sum_rpow (s := univ)
      (f := fun j : Fin 10 => hNorm (mulMat h (tenCopyMat a b j)) ^ expQ0) hp
    simp only [abs_of_nonneg (Real.rpow_nonneg (hNorm_nonneg _) _)] at hj
    have hcard : (#(univ : Finset (Fin 10)) : ℝ) = 10 := by simp
    rw [hcard] at hj
    refine hj.trans_eq ?_
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← Real.rpow_mul (hNorm_nonneg _)]
    congr 1
    unfold expQ0 expQ1
    norm_num
  have hcoeff : (10 : ℝ) ^ (expQ1 / expQ0 - 1) ≤ (100145 / 100000 : ℝ) ^ (expQ1 / expQ0) := by
    have hr1 : expQ1 / expQ0 - 1 = (1 : ℝ) / 1649 := by unfold expQ0 expQ1; norm_num
    have hr2 : expQ1 / expQ0 = (1650 : ℝ) / 1649 := by unfold expQ0 expQ1; norm_num
    rw [hr1, hr2]
    have hle := Real.rpow_le_rpow (by norm_num) hpow10 (by norm_num : (0 : ℝ) ≤ 1 / 1649)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hle
    simpa [div_eq_mul_inv] using hle
  have hmain0 : 0 ≤ (100145 / 100000 : ℝ) * hNorm h ^ expQ0 :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (hNorm_nonneg _) _)
  have hstep1 : ((100145 / 100000 : ℝ) * hNorm h ^ expQ0) ^ (expQ1 / expQ0) ≤
      (∑ j : Fin 10, hNorm (mulMat h (tenCopyMat a b j)) ^ expQ0) ^ (expQ1 / expQ0) :=
    Real.rpow_le_rpow hmain0 hmain (by unfold expQ0 expQ1; norm_num)
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (hNorm_nonneg _) _),
    ← Real.rpow_mul (hNorm_nonneg _)] at hstep1
  have hexp : expQ0 * (expQ1 / expQ0) = expQ1 := by unfold expQ0 expQ1; norm_num
  rw [hexp] at hstep1
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ (expQ1 / expQ0 - 1) := by positivity
  have hcomb : (10 : ℝ) ^ (expQ1 / expQ0 - 1) * hNorm h ^ expQ1 ≤
      (10 : ℝ) ^ (expQ1 / expQ0 - 1) *
        ∑ j : Fin 10, hNorm (mulMat h (tenCopyMat a b j)) ^ expQ1 :=
    (mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (hNorm_nonneg _) _)).trans
      (hstep1.trans hpm)
  exact le_of_mul_le_mul_left hcomb h10pos

/-- **Greedy leaf-splitting theorem**: for every `k : ℕ`, there exists a `RecTree` with
`N = 1 + 9 k` leaves such that, for `h₀ = ![0, 0, 1, 1]`, every leaf test `h_ℓ` lies in `InCone`
and has `hNorm h_ℓ ≥ (2 / 100) * N ^ (-1649 / 2500)`. -/
theorem exists_recTree_leaf_bound {a b : ℝ} (hab : FixedBox a b) (k : ℕ) :
    let h₀ : Fin 4 → ℝ := ![0, 0, 1, 1]
    ∃ T : RecTree, T.numLeaves = 1 + 9 * k ∧
      (∀ ℓ : T.Leaf, InCone (leafTest a b T h₀ ℓ)) ∧
      ∀ ℓ : T.Leaf,
        (2 / 100 : ℝ) * ((1 + 9 * k : ℕ) : ℝ) ^ (-(1649 / 2500 : ℝ)) ≤
          hNorm (leafTest a b T h₀ ℓ) := by
  intro h₀
  have hh0 : InCone h₀ := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp [h₀]
    · simp [h₀]
    · simp [h₀]
  have hnorm0 : 1 ≤ hNorm h₀ := by
    have hL : (1 : ℝ) ≤ LForm h₀ := by
      simp only [LForm, mean3, h₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    exact hL.trans (LForm_le_hNorm h₀)
  -- Stronger inductive invariant: `∑_ℓ |h_ℓ|^Q ≥ 1` and `∀ ℓ₁ ℓ₂, 0.02 |h_{ℓ₁}| ≤ |h_{ℓ₂}|`.
  suffices hstrong : ∃ T : RecTree, T.numLeaves = 1 + 9 * k ∧
      (∀ ℓ : T.Leaf, InCone (leafTest a b T h₀ ℓ)) ∧
      (1 : ℝ) ≤ ∑ ℓ : T.Leaf, hNorm (leafTest a b T h₀ ℓ) ^ expQ1 ∧
      ∀ ℓ₁ ℓ₂ : T.Leaf, (2 / 100 : ℝ) * hNorm (leafTest a b T h₀ ℓ₁) ≤
        hNorm (leafTest a b T h₀ ℓ₂) by
    obtain ⟨T, hN, hcone, hsum, hratio⟩ := hstrong
    refine ⟨T, hN, hcone, fun ℓ => ?_⟩
    have hne : Nonempty T.Leaf := by
      rw [← Fintype.card_pos_iff, RecTree.card_leaf, hN]; omega
    obtain ⟨ℓmax, -, hmax⟩ := exists_max_image univ
      (fun ℓ' : T.Leaf => hNorm (leafTest a b T h₀ ℓ')) univ_nonempty
    have hmax_pow :
        (1 : ℝ) ≤ ((1 + 9 * k : ℕ) : ℝ) * hNorm (leafTest a b T h₀ ℓmax) ^ expQ1 := by
      calc (1 : ℝ) ≤ ∑ ℓ' : T.Leaf, hNorm (leafTest a b T h₀ ℓ') ^ expQ1 := hsum
        _ ≤ ∑ _ℓ' : T.Leaf, hNorm (leafTest a b T h₀ ℓmax) ^ expQ1 :=
            sum_le_sum fun ℓ' _ => Real.rpow_le_rpow (hNorm_nonneg _)
              (hmax ℓ' (mem_univ _)) (by unfold expQ1; norm_num)
        _ = ((1 + 9 * k : ℕ) : ℝ) * hNorm (leafTest a b T h₀ ℓmax) ^ expQ1 := by
            rw [sum_const, card_univ, RecTree.card_leaf, hN, nsmul_eq_mul]
    have hNpos : (0 : ℝ) < ((1 + 9 * k : ℕ) : ℝ) := by positivity
    have hmax_ge : ((1 + 9 * k : ℕ) : ℝ) ^ (-(1649 / 2500 : ℝ)) ≤
        hNorm (leafTest a b T h₀ ℓmax) := by
      have hdiv : ((1 + 9 * k : ℕ) : ℝ)⁻¹ ≤ hNorm (leafTest a b T h₀ ℓmax) ^ expQ1 := by
        rw [inv_eq_one_div, div_le_iff₀ hNpos, mul_comm]
        exact hmax_pow
      have hr := Real.rpow_le_rpow (by positivity) hdiv
        (by norm_num : (0 : ℝ) ≤ 1649 / 2500)
      rw [← Real.rpow_neg_one, ← Real.rpow_mul hNpos.le,
        ← Real.rpow_mul (hNorm_nonneg _)] at hr
      have h1 : expQ1 * (1649 / 2500 : ℝ) = 1 := by unfold expQ1; norm_num
      rw [h1, Real.rpow_one] at hr
      simpa using hr
    exact (mul_le_mul_of_nonneg_left hmax_ge (by norm_num)).trans (hratio ℓmax ℓ)
  induction k with
  | zero =>
    refine ⟨.leaf, rfl, fun _ => hh0, ?_, fun _ _ => ?_⟩
    · change (1 : ℝ) ≤ ∑ _ℓ : PUnit, hNorm h₀ ^ expQ1
      simp only [Fintype.sum_unique]
      exact Real.one_le_rpow hnorm0 (by unfold expQ1; norm_num)
    · change (2 / 100 : ℝ) * hNorm h₀ ≤ hNorm h₀
      nlinarith [hNorm_nonneg h₀]
  | succ k ih =>
    obtain ⟨T, hN, hcone, hsum, hratio⟩ := ih
    have hne : Nonempty T.Leaf := by
      rw [← Fintype.card_pos_iff, RecTree.card_leaf, hN]; omega
    obtain ⟨ℓ₀, -, hmax⟩ := exists_max_image univ
      (fun ℓ' : T.Leaf => hNorm (leafTest a b T h₀ ℓ')) univ_nonempty
    refine ⟨T.splitLeaf ℓ₀, ?_, ?_, ?_, ?_⟩
    · rw [RecTree.numLeaves_splitLeaf, hN]; omega
    · intro ℓ
      rcases leafTest_splitLeaf_cases a b T h₀ ℓ₀ ℓ with ⟨ℓ', _, heq⟩ | ⟨j, heq⟩
      · rw [heq]; exact hcone ℓ'
      · rw [heq]; exact inCone_mulMat_tenCopyMat hab (hcone ℓ₀) j
    · rw [sum_leafTest_splitLeaf (φ := fun v => hNorm v ^ expQ1)]
      have hgrow := sum_hNorm_rpow_Q_ge hab (hcone ℓ₀)
      linarith
    · intro ℓ₁ ℓ₂
      have hle_max : hNorm (leafTest a b (T.splitLeaf ℓ₀) h₀ ℓ₁) ≤
          hNorm (leafTest a b T h₀ ℓ₀) := by
        rcases leafTest_splitLeaf_cases a b T h₀ ℓ₀ ℓ₁ with ⟨ℓ', _, heq⟩ | ⟨j, heq⟩
        · rw [heq]; exact hmax ℓ' (mem_univ _)
        · rw [heq]
          have h55 := ((sum_hNorm_rpow_ge hab (hcone ℓ₀)).2 j).2
          linarith [hNorm_nonneg (leafTest a b T h₀ ℓ₀)]
      have hge_min : (2 / 100 : ℝ) * hNorm (leafTest a b T h₀ ℓ₀) ≤
          hNorm (leafTest a b (T.splitLeaf ℓ₀) h₀ ℓ₂) := by
        rcases leafTest_splitLeaf_cases a b T h₀ ℓ₀ ℓ₂ with ⟨ℓ', _, heq⟩ | ⟨j, heq⟩
        · rw [heq]; exact hratio ℓ₀ ℓ'
        · rw [heq]; exact ((sum_hNorm_rpow_ge hab (hcone ℓ₀)).2 j).1
      nlinarith

end Percolation.Influence.LowerBound
