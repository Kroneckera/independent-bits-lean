/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Interpolation.IntegerMatrix
public import Percolation.Undecidability.Lattice.UniformFlag.Rule.Tests

/-!
# Readout inequalities and integer frames

Outline: `GUIDE.md` §10.18. The residuals give bounds on ratios and signs. A matrix close to a
nonzero scalar matrix is invertible, and a nonsingular integer frame gives the coordinates of
every mark a common denominator.
-/

@[expose] public section

open Filter Finset PosetLaws

namespace Percolation.Lattice.UniformFlag

/-- From `0 < G`, `0 < w < 1 / 2`, and `w < |G - 1|`, we have `w / 2 < |Real.log G|`. -/
private theorem half_lt_abs_log_of_sub_one {w G : ℝ} (hw0 : 0 < w) (hw_half : w < 1 / 2)
    (hG0 : 0 < G) (hG : w < |G - 1|) : w / 2 < |Real.log G| := by
  rcases lt_or_ge G 1 with hlt | hge
  · have h1 : w < 1 - G := by rw [abs_of_neg (by linarith)] at hG; linarith
    have hlog : Real.log G ≤ G - 1 := Real.log_le_sub_one_of_pos hG0
    have hneg : Real.log G < -w := by linarith
    rw [abs_of_neg (by linarith)]
    linarith
  · have h1 : w < G - 1 := by rwa [abs_of_nonneg (by linarith)] at hG
    have hlog_nn : 0 ≤ Real.log G := Real.log_nonneg hge
    rw [abs_of_nonneg hlog_nn]
    rcases le_or_gt 2 G with h2 | h2
    · have hl2 : 1 / 2 ≤ Real.log 2 := by
        linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlG : Real.log 2 ≤ Real.log G := Real.log_le_log (by norm_num) h2
      linarith
    · have hlG : 1 - G⁻¹ ≤ Real.log G := Real.one_sub_inv_le_log_of_pos hG0
      have hdiv : w / 2 < (G - 1) / G := by
        rw [div_lt_div_iff₀ (by norm_num) hG0]; nlinarith
      have heq : 1 - G⁻¹ = (G - 1) / G := by field_simp [hG0.ne']
      linarith

/-- Unpack all numerical inequalities from `readoutTests` (G-gap, R-ratios, Y-shift, V-ratios,
sign tests, and M lower bound). -/
theorem readout_bounds_of_accepts {d b g C_cl : ℕ}
    {ph : ScaleBlock} {cl : ClockBlock} (hcl : cl.Sound d C_cl)
    {p : unitInterval} (hp : 0 < p) (hpc : p < criticalBias d) {P : PolyList ℕ} {x : ℕ → Site d}
    (hacc : Accepts (ruleTests ph cl (ruleMargin d b g C_cl) d b g P) (pairReading p x))
    (hw0 : 0 < ph.scale.eval (pairReading p x))
    (hw_half : ph.scale.eval (pairReading p x) < 1 / 2) :
    let w := ph.scale.eval (pairReading p x)
    let S := (cl.time (clock2Off ph.labels cl.extraLabels)).eval (pairReading p x)
    let G := (rForm ph.labels cl.extraLabels d 0 (uLabel ph.labels cl.extraLabels 0)).eval
      (pairReading p x)
    0 < G ∧ w / 2 < |Real.log G| ∧
      (∀ i j : Fin d,
        |(rForm ph.labels cl.extraLabels d i.val (uLabel ph.labels cl.extraLabels j.val)).eval
            (pairReading p x) / (if i = j then G else 1) - 1| < Real.exp (-S)) ∧
      (∀ i : Fin d,
        |twoPoint p (x (y'Label ph.labels cl.extraLabels d i.val)) (x 0) /
          twoPoint p (x (yLabel ph.labels cl.extraLabels d i.val)) (x 0) - 1| <
            Real.exp (-S)) ∧
      (∀ i j : Fin d, j.val ≠ (i.val + 1) % d →
        (vForm ph.labels cl.extraLabels d i.val
            (uLabel ph.labels cl.extraLabels ((i.val + 1) % d))).eval (pairReading p x) ≠ 0 ∧
        |(vForm ph.labels cl.extraLabels d i.val
            (uLabel ph.labels cl.extraLabels j.val)).eval (pairReading p x) /
          (vForm ph.labels cl.extraLabels d i.val
            (uLabel ph.labels cl.extraLabels ((i.val + 1) % d))).eval (pairReading p x)| <
            Real.exp (-S)) ∧
      (∀ s ≤ b, 2 < (rForm ph.labels cl.extraLabels d (s % d)
        (markLabel ph.labels cl.extraLabels d (s / d))).eval (pairReading p x)) ∧
      1 / w < |(slotForm ph.labels cl.extraLabels d b).eval (pairReading p x)| := by
  intro w S G
  have hacc_static : Accepts (staticTests ph cl d b) (pairReading p x) :=
    AcceptsWithin.left (AcceptsWithin.left hacc)
  have hacc_c2 : Accepts (cl.tests (clock2Off ph.labels cl.extraLabels)) (pairReading p x) :=
    AcceptsWithin.right (AcceptsWithin.left (AcceptsWithin.left hacc_static))
  have hacc_ro : Accepts (readoutTests ph cl d b) (pairReading p x) :=
    AcceptsWithin.right hacc_static
  obtain ⟨-, hS2_nn, -, -, -⟩ := hcl.2 (clock2Off ph.labels cl.extraLabels) p hp hpc x hacc_c2
  set S2 := cl.time (clock2Off ph.labels cl.extraLabels)
  have hr_def : ∀ i X, (rForm ph.labels cl.extraLabels d i X).Defined (pairReading p x) :=
    defined_rForm hp
  have hr_pos : ∀ i X, 0 < (rForm ph.labels cl.extraLabels d i X).eval (pairReading p x) :=
    eval_rForm_pos hp
  have hG0 : 0 < G := hr_pos 0 _
  have hG_log : w / 2 < |Real.log G| := by
    have hmem : ph.scale / (rForm ph.labels cl.extraLabels d 0
        (uLabel ph.labels cl.extraLabels 0) - 1) ∈ readoutTests ph cl d b := by
      simp only [readoutTests, readoutTestsRaw, List.mem_append, List.mem_cons]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inl trivial))))))
    have hdef := (RatForm.defined_div.1 (hacc_ro.defined hmem)).2.2
    have hlt := hacc_ro.abs_eval_lt_one hmem
    rw [RatForm.eval_div, RatForm.eval_sub (hr_def 0 _) RatForm.defined_one, RatForm.eval_one,
      abs_div, abs_of_pos hw0] at hlt
    rw [RatForm.eval_sub (hr_def 0 _) RatForm.defined_one, RatForm.eval_one] at hdef
    have habs_pos : 0 < |G - 1| := abs_pos.2 hdef
    have hGw : w < |G - 1| := (div_lt_one habs_pos).1 hlt
    exact half_lt_abs_log_of_sub_one hw0 hw_half hG0 hGw
  refine ⟨hG0, hG_log, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    set expr := if i.val = j.val then
      rForm ph.labels cl.extraLabels d i.val (uLabel ph.labels cl.extraLabels j.val) /
        rForm ph.labels cl.extraLabels d 0 (uLabel ph.labels cl.extraLabels 0) - 1
      else rForm ph.labels cl.extraLabels d i.val (uLabel ph.labels cl.extraLabels j.val) - 1
    have hmem : S2.testExpMul expr ∈ readoutTests ph cl d b := by
      simp only [readoutTests, readoutTestsRaw, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range]
      exact .inl (.inl (.inl (.inl (.inl (.inr ⟨i.val, i.isLt, j.val, j.isLt, rfl⟩)))))
    obtain ⟨-, -, hlt⟩ := hacc_ro.abs_eval_lt_exp hS2_nn hmem
    by_cases hij : i = j
    · subst hij
      have hdiv_def : (rForm ph.labels cl.extraLabels d i.val
          (uLabel ph.labels cl.extraLabels i.val) /
          rForm ph.labels cl.extraLabels d 0
            (uLabel ph.labels cl.extraLabels 0)).Defined (pairReading p x) :=
        RatForm.defined_div.2 ⟨hr_def _ _, hr_def _ _, hG0.ne'⟩
      simpa only [expr, ↓reduceIte, RatForm.eval_sub hdiv_def RatForm.defined_one,
        RatForm.eval_div, RatForm.eval_one] using hlt
    · have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simpa only [expr, hij, hij', ↓reduceIte, RatForm.eval_sub (hr_def _ _) RatForm.defined_one,
        RatForm.eval_one, div_one] using hlt
  · intro i
    set expr := pairVar (y'Label ph.labels cl.extraLabels d i.val) 0 /
      pairVar (yLabel ph.labels cl.extraLabels d i.val) 0 - 1
    have hmem : S2.testExpMul expr ∈ readoutTests ph cl d b := by
      simp only [readoutTests, readoutTestsRaw, List.mem_append, List.mem_map, List.mem_range]
      exact .inl (.inl (.inl (.inl (.inr ⟨i.val, i.isLt, rfl⟩))))
    obtain ⟨-, -, hlt⟩ := hacc_ro.abs_eval_lt_exp hS2_nn hmem
    have hdiv_def : (pairVar (y'Label ph.labels cl.extraLabels d i.val) 0 /
        pairVar (yLabel ph.labels cl.extraLabels d i.val) 0).Defined (pairReading p x) :=
      RatForm.defined_div.2 ⟨defined_pairVar _ _ _, defined_pairVar _ _ _, by
        rw [eval_pairVar]; exact (twoPoint_pos hp _ _).ne'⟩
    simpa only [expr, RatForm.eval_sub hdiv_def RatForm.defined_one, RatForm.eval_div,
      RatForm.eval_one, eval_pairVar] using hlt
  · intro i j hne
    set ip := (i.val + 1) % d
    set expr := vForm ph.labels cl.extraLabels d i.val (uLabel ph.labels cl.extraLabels j.val) /
      vForm ph.labels cl.extraLabels d i.val (uLabel ph.labels cl.extraLabels ip)
    have hmem : S2.testExpMul expr ∈ readoutTests ph cl d b := by
      simp only [readoutTests, readoutTestsRaw, List.mem_append, List.mem_flatMap, List.mem_range]
      refine .inl (.inl (.inl (.inr ⟨i.val, i.isLt, j.val, j.isLt, ?_⟩)))
      simp [ip, hne, expr, S2]
    obtain ⟨-, hdef, hlt⟩ := hacc_ro.abs_eval_lt_exp hS2_nn hmem
    refine ⟨(RatForm.defined_div.1 hdef).2.2, ?_⟩
    simpa only [expr, RatForm.eval_div] using hlt
  · intro s hs
    have hmem : .const 2 / rForm ph.labels cl.extraLabels d (s % d)
        (markLabel ph.labels cl.extraLabels d (s / d)) ∈ readoutTests ph cl d b := by
      simp only [readoutTests, readoutTestsRaw, List.mem_append, List.mem_map, List.mem_range]
      exact .inl (.inr ⟨s, by omega, rfl⟩)
    have hlt := hacc_ro.abs_eval_lt_one hmem
    have hpR := hr_pos (s % d) (markLabel ph.labels cl.extraLabels d (s / d))
    rw [RatForm.eval_div, RatForm.eval_const, Rat.cast_ofNat, abs_div,
      abs_of_pos two_pos, abs_of_pos hpR, div_lt_one hpR] at hlt
    exact hlt
  · have hmem : 1 / (ph.scale * slotForm ph.labels cl.extraLabels d b) ∈
        readoutTests ph cl d b := by
      simp only [readoutTests, readoutTestsRaw, List.mem_append, List.mem_singleton]
      exact .inr trivial
    have hdef := (RatForm.defined_div.1 (hacc_ro.defined hmem)).2.2
    have hlt := hacc_ro.abs_eval_lt_one hmem
    rw [RatForm.eval_mul] at hdef
    have hsb_ne : (slotForm ph.labels cl.extraLabels d b).eval (pairReading p x) ≠ 0 :=
      (mul_ne_zero_iff.1 hdef).2
    rw [RatForm.eval_div, RatForm.eval_one, RatForm.eval_mul, abs_div, abs_one, abs_mul,
      abs_of_pos hw0, div_lt_one (mul_pos hw0 (abs_pos.2 hsb_ne))] at hlt
    exact (div_lt_iff₀' hw0).2 hlt

/-- **Gershgorin invertibility:** if `T * U = α • I + E` entrywise with `|E i j| ≤ ε` and
`d * ε < |α|`, then `U` is nonsingular (`U.det ≠ 0`). -/
theorem det_ne_zero_of_mul_approx_scalar {d : ℕ} {T U : Matrix (Fin d) (Fin d) ℝ}
    {α ε : ℝ} (hε : 0 ≤ ε) (hgap : (d : ℝ) * ε < |α|)
    (hTU : ∀ i j : Fin d, |(T * U) i j - (if i = j then α else 0)| ≤ ε) :
    U.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hUv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    obtain ⟨j, _⟩ := Function.ne_iff.1 hv0
    exact ⟨j, Finset.mem_univ j⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) hne
  have hvi₀ : 0 < |v i₀| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
    exact (abs_pos.2 hj).trans_le (hi₀ j (Finset.mem_univ j))
  have hzero : Matrix.mulVec (T * U) v i₀ = 0 := by
    rw [← Matrix.mulVec_mulVec, hUv, Matrix.mulVec_zero, Pi.zero_apply]
  have hsplit : α * v i₀ = -∑ j : Fin d, ((T * U) i₀ j - (if i₀ = j then α else 0)) * v j := by
    have hsum : ∑ j : Fin d, (if i₀ = j then α else 0) * v j = α * v i₀ := by
      simp [ite_mul]
    have hsub : (∑ j : Fin d, (T * U) i₀ j * v j) -
        ∑ j : Fin d, (if i₀ = j then α else 0) * v j =
        ∑ j : Fin d, ((T * U) i₀ j - (if i₀ = j then α else 0)) * v j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    change ∑ j : Fin d, (T * U) i₀ j * v j = 0 at hzero
    linarith
  have hle : |α| * |v i₀| ≤ (d : ℝ) * ε * |v i₀| := by
    calc |α| * |v i₀| = |α * v i₀| := (abs_mul α (v i₀)).symm
      _ = |∑ j : Fin d, ((T * U) i₀ j - (if i₀ = j then α else 0)) * v j| := by
          rw [hsplit, abs_neg]
      _ ≤ ∑ j : Fin d, |((T * U) i₀ j - (if i₀ = j then α else 0)) * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |(T * U) i₀ j - (if i₀ = j then α else 0)| * |v j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ _j : Fin d, ε * |v i₀| := Finset.sum_le_sum fun j _ =>
          mul_le_mul (hTU i₀ j) (hi₀ j (Finset.mem_univ j)) (abs_nonneg _) hε
      _ = (d : ℝ) * ε * |v i₀| := by simp [mul_assoc]
  have hle' := le_of_mul_le_mul_right hle hvi₀
  linarith

/-- For a nonsingular integer matrix `U : Matrix (Fin d) (Fin d) ℤ` with entries `|U i j| ≤ L`,
its rational inverse on any integer vector `z : Site d` has denominator `D = U.det.natAbs`
(`1 ≤ D ≤ d! * L^d`) and entries bounded by `d! * L^(d - 1) * supNorm z`. -/
theorem bounds_of_int_frame {d L : ℕ} {U : Matrix (Fin d) (Fin d) ℤ}
    (hL : ∀ i j, |U i j| ≤ L) (hU : U.det ≠ 0) :
    let D : ℕ := U.det.natAbs
    1 ≤ D ∧ D ≤ d.factorial * L ^ d ∧
      ∀ z : Site d,
        let y : Fin d → ℚ := Matrix.mulVec (U.map (Int.cast : ℤ → ℚ))⁻¹ (fun i => (z i : ℚ))
        (∀ j, ∃ n : ℤ, y j = (n : ℚ) / (D : ℚ)) ∧
        (∀ j, |(y j : ℝ)| ≤ (d.factorial : ℝ) * (L : ℝ) ^ (d - 1) * (supNorm z : ℝ)) ∧
        (∀ i, ∑ j : Fin d, (U i j : ℝ) * (y j : ℝ) = (z i : ℝ)) := by
  intro D
  have hDpos : 1 ≤ D := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hU)
  have hDle : D ≤ d.factorial * L ^ d := by
    have h1 := Matrix.abs_det_le hL
    rw [Fintype.card_fin] at h1
    exact_mod_cast (show (D : ℤ) ≤ d.factorial * (L : ℤ) ^ d by
      rwa [show (D : ℤ) = |U.det| from Int.natCast_natAbs U.det])
  refine ⟨hDpos, hDle, fun z => ?_⟩
  intro y
  have hy_eq_R : ∀ j, (y j : ℝ) =
      Matrix.mulVec (U.map (Int.cast : ℤ → ℝ))⁻¹ (fun i => (z i : ℝ)) j := fun j => by
    simp only [y, Matrix.mulVec, dotProduct, Matrix.inv_map_intCast_apply, Rat.cast_sum,
      Rat.cast_mul, Rat.cast_div, Rat.cast_intCast]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hdvd : U.det ∣ (D : ℤ) := Int.natAbs_dvd.1 (by simp [D])
    obtain ⟨a, ha⟩ := Matrix.exists_intCast_eq_mul_inv_mulVec_of_dvd (K := ℚ) hU hdvd z j
    refine ⟨a, ?_⟩
    have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
    have ha' : (a : ℚ) = (D : ℚ) * y j := by simpa [y] using ha
    rw [ha', mul_div_cancel_left₀ _ hDne]
  · intro j
    rw [hy_eq_R j]
    have h1 := Matrix.abs_inv_mulVec_le (K := ℝ) hL hU (y := fun i => (z i : ℝ))
      (B := (supNorm z : ℝ)) (fun i => by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast natAbs_le_supNorm z i) j
    rwa [Fintype.card_fin] at h1
  · intro i
    have hdetR : (U.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      rw [← Int.cast_det]; exact Int.cast_ne_zero.2 hU
    have hmul : Matrix.mulVec (U.map (Int.cast : ℤ → ℝ))
        (Matrix.mulVec (U.map (Int.cast : ℤ → ℝ))⁻¹ (fun k => (z k : ℝ))) =
        fun k => (z k : ℝ) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetR),
        Matrix.one_mulVec]
    have h1 := congrFun hmul i
    simpa [Matrix.mulVec, dotProduct, hy_eq_R] using h1

end Percolation.Lattice.UniformFlag
