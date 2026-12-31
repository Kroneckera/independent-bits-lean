/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Degree
public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Sound.Main
public import Percolation.Undecidability.Lattice.FixedBias.MixedRuler.Witness.Main

/-!
# The mixed-ruler compiler for a fixed kernel

Outline: `GUIDE.md` §10.17. Choose the moduli and the threshold for the reward, then take
a large penalty and approximate the unit-step value by a rational. The resulting compiler
is computable even though no algorithm for recovering the parameters from the kernel is needed.
-/

@[expose] public section

open PosetLaws

namespace Percolation.Lattice.MixedRuler

open Filter
open scoped Topology

variable {d : ℕ} {K : Site d → ℝ}

private theorem exists_box_min_pos (E : KernelExpansion d K) (N : ℕ) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : Site d, supNorm x ≤ N → m ≤ K x := by
  have hne : (box d N).Nonempty := ⟨0, mem_box.2 (by simp)⟩
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image (box d N) K hne
  exact ⟨K x₀, E.pos x₀, fun x hx => hmin x (mem_box.2 hx)⟩

private theorem exists_log_pow_div_rpow_lt (C : ℝ) (k : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ N : ℝ, 2 ≤ N ∧ ∀ x : ℝ, N ≤ x → C * (1 + Real.log x) ^ k / x ^ α < ε := by
  have hlim := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hα).tendsto_div_nhds_zero
  have hlim' := hlim.const_mul (|C| * 2 ^ k)
  rw [mul_zero] at hlim'
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hlim'.eventually (gt_mem_nhds hε)).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)))
  refine ⟨max 2 N, le_max_left _ _, fun x hx => ?_⟩
  obtain ⟨hsmall, hlog⟩ := hN x ((le_max_right _ _).trans hx)
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 2).trans ((le_max_left _ _).trans hx)
  rw [Real.rpow_natCast, ← mul_div_assoc, mul_assoc, ← mul_pow] at hsmall
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hx0 _)) hsmall
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (pow_nonneg (by linarith) _) (abs_nonneg _)

/-- Choose a single scale that works in both uses of a unit displacement. -/
private theorem exists_stepScale (E : KernelExpansion d K) : ∃ C, 2 ≤ C ∧ StepScale E C := by
  let C := max (4 * (d + 20 * E.scale))
    (max (640 * E.scale ^ 3 * (d + 20 * E.scale) + 1) (1280 * E.scale ^ 3))
  have hC : StepScale E C :=
    ⟨le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
  exact ⟨C, by linarith only [hC.log_le, E.one_le_scale, Nat.cast_nonneg (α := ℝ) d], hC⟩

/-- A lower bound on the mark sizes makes each logarithmic error smaller than its share
of the sign margin. -/
private theorem exists_mark_cutoff {C rate : ℝ} {b : ℕ} (hC : 2 ≤ C) (hl : 0 < rate) (hb : 1 ≤ b) :
    ∃ N : ℕ, C ≤ (N : ℝ) ∧ C / (N : ℝ) ≤ rate / (8 * (b : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max C (8 * (b : ℝ) * C / rate))
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hN
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨N, h₁, ?_⟩
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  linarith only [(div_le_iff₀ hl).mp h₂]

/-- One cutoff suffices for the three rounding errors as well as the geometric estimates. -/
private theorem exists_probe_cutoff (C₀ C₁ C₂ C_H C_r B : ℝ) (g : ℕ) :
    ∃ N : ℕ, max C₀ C₁ ≤ (N : ℝ) ∧ C₂ ≤ (N : ℝ) ∧
      (∀ y : ℝ, N ≤ y → C_r * (1 + Real.log y) ^ 2 / y ^ (1 / 4 : ℝ) < 1) ∧
      (∀ y : ℝ, N ≤ y →
        (C_H * (g : ℝ) * (B + 3) ^ (g - 1) * C_r) * (1 + Real.log y) ^ (g - 1 + 2) /
          y ^ (1 / 8 : ℝ) < 1 / 2) ∧
      ∀ y : ℝ, N ≤ y → (C_H * C_r) * (1 + Real.log y) ^ 2 / y ^ (1 / 8 : ℝ) < 1 / 2 := by
  obtain ⟨A, -, hA⟩ := exists_log_pow_div_rpow_lt C_r 2 (by norm_num : (0 : ℝ) < 1 / 4) one_pos
  obtain ⟨G, -, hG⟩ := exists_log_pow_div_rpow_lt
    (C_H * (g : ℝ) * (B + 3) ^ (g - 1) * C_r) (g - 1 + 2) (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨J, -, hJ⟩ := exists_log_pow_div_rpow_lt (C_H * C_r) 2
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N, hN⟩ := exists_nat_ge (max (max (max C₀ C₁) C₂) (max A (max G J)))
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := (show (max C₀ C₁ ≤ (N : ℝ) ∧ C₂ ≤ N) ∧ A ≤ N ∧ G ≤ N ∧ J ≤ N
    from by simpa only [max_le_iff] using hN)
  exact ⟨N, h₁, h₂, fun y hy => hA y (h₃.trans hy), fun y hy => hG y (h₄.trans hy),
    fun y hy => hJ y (h₅.trans hy)⟩

/-- Choose the penalty before approximating the value at a unit step. -/
private theorem exists_penalty_approx {gap m β : ℝ} (hgap : 0 < gap) (hm : 0 < m)
    (hβ : 0 < β) (hβ₁ : β < 1) (C u : ℝ) :
    ∃ (M : ℕ) (q : ℚ), 1 ≤ M ∧ 2 / (M : ℝ) ≤ gap ∧ 1 / (M : ℝ) < m ∧ 8 * C ^ 2 ≤ M ∧
      |(q : ℝ) - u| < 1 / M ∧ |(q : ℝ) - u| < β / (4 * (M : ℝ)) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max (max (2 / gap) (1 / m)) (8 * C ^ 2))
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hM
  obtain ⟨h₃, h₄⟩ := max_lt_iff.mp h₁
  have hp : (0 : ℝ) < M := (by positivity : (0 : ℝ) < 1 / m).trans h₄
  have hδ : 0 < β / (4 * (M : ℝ)) := by positivity
  obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn (show u - β / (4 * (M : ℝ)) < u + β / (4 * M) by
    linarith only [hδ])
  have hq : |(q : ℝ) - u| < β / (4 * (M : ℝ)) := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨M, q, Nat.cast_pos.mp hp, ?_, ?_, h₂.le, hq.trans ?_, hq⟩
  · rw [div_le_iff₀ hp, mul_comm]
    exact ((div_lt_iff₀ hgap).mp h₃).le
  · rw [div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ hm).mp h₄
  · rw [← div_div, div_lt_div_iff_of_pos_right hp]
    linarith only [hβ₁]

/-- One choice of finite certificate works for every input of the prescribed size. -/
theorem exists_param_iff (hd : 2 ≤ d) (E : KernelExpansion d K) {b g : ℕ}
    (hb : 1 ≤ b) :
    ∃ param : MixedRulerParam, ∀ D : PolyList ℕ, D.UsesOnly {i | i < b} → D.degree ≤ g →
      ((∃ x : ℕ → Site d, (mixedRulerPoly param b g D).eval (pairReadingK K x) < 0) ↔
        D.HasPosRoot) := by
  have hd0 : 0 < d := Nat.lt_of_succ_lt hd
  let i₀ : Fin d := ⟨0, hd0⟩
  set lam : ℝ := E.norm (Pi.single i₀ 1)
  have hlam : 0 < lam := E.norm_single_pos i₀
  obtain ⟨C₀, hC₀2, hscale⟩ := exists_stepScale E
  obtain ⟨C₁, cW, CW, hC₁2, hcW_pos, hcW_le, h2step⟩ := E.exists_mixedDiff_step_bound hd
  obtain ⟨N₀, hN₀_C₀, hN₀_lam⟩ := exists_mark_cutoff hC₀2 hlam hb
  obtain ⟨modList, -, hmod_odd, hmod_cop⟩ := exists_coprime_odd_moduli b N₀
  have hexp_lt : Real.exp (((b : ℝ) - 3 / 4) * lam) < Real.exp (((b : ℝ) - 1 / 8) * lam) :=
    Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (by linarith only) hlam)
  obtain ⟨ρ, hρ_lo, hρ_hi⟩ := exists_rat_btwn hexp_lt
  have hρ_pos : 0 < (ρ : ℝ) := (Real.exp_pos _).trans hρ_lo
  set E₀ : ℝ := Real.exp (((b : ℝ) - 1 / 8) * lam)
  set β : ℝ := (E₀ - (ρ : ℝ)) / (2 * (E₀ + 1))
  have hE0_pos : 0 < E₀ := Real.exp_pos _
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hρ_hi) (by positivity)
  have hβ_lt1 : β < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hρ_pos, hE0_pos])
  -- Soundness thresholds (independent of `D` and `q`) and penalty `M`
  set B_y : ℝ := C₀ * (2 * CW) ^ (3 / 4 : ℝ)
  set B_V : ℝ := (|Real.log (2 * E.decayConst * Real.exp lam)| +
    |Real.log (4 * cW ^ 2 / 9)| + 2) / lam
  set B₀ : ℝ := max 1 (max B_y B_V)
  have hB₀1 : 1 ≤ B₀ := le_max_left _ _
  have hB₀_y : B_y ≤ B₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hB₀_V : B_V ≤ B₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C₂, hC₂2, h3step⟩ := E.exists_transverse_step_bound hB₀1
  set C_H : ℝ := max 1 ((9 / (2 * cW ^ 2)) ^ (1 / 16 : ℝ))
  set C_r : ℝ := (C₂ * (1 + B₀) ^ 2 + C₂ + 2 * B₀ * C₁ * (2 * CW) ^ (3 / 2 : ℝ) +
    (2 * CW) ^ (1 / 2 : ℝ) * (3 * CW * B₀ + C₂ * (1 + B₀) ^ 2)) / (2 * cW / 3)
  obtain ⟨N, hN₁, hN₂, hN_eps, hN_G, hN_J⟩ := exists_probe_cutoff C₀ C₁ C₂ C_H C_r B₀ g
  obtain ⟨m, hm, hbox⟩ := exists_box_min_pos E N
  obtain ⟨M, q, hM1, hgap, hsmall, hM, hq, hqβ⟩ :=
    exists_penalty_approx E.unitGap_pos hm hβ_pos hβ_lt1 (max C₀ C₁) (K (step i₀))
  let param : MixedRulerParam := ⟨modList, q, ρ, M⟩
  have hm_odd : ∀ i < b, 2 * halfMod param i + 1 = modulus param i := fun i hi => by
    obtain ⟨⟨k, hk⟩, -⟩ := hmod_odd i hi
    simp only [halfMod, modulus, param, hk]
    omega
  have hh_ge : ∀ i < b, N₀ ≤ halfMod param i := fun i hi => by
    have h1 := (hmod_odd i hi).2
    have h2 := hm_odd i hi
    simp only [modulus, param] at h2 ⊢
    omega
  have hcop : ∀ i < b, ∀ j < b, i ≠ j → Nat.Coprime (modulus param i) (modulus param j) :=
    fun i hi j hj hij => hmod_cop i hi j hj hij
  refine ⟨param, fun D hD hDg => ⟨fun ⟨x₀, hx₀⟩ => ?_, fun hroot => ?_⟩⟩
  · exact mixedRuler_sound hd E hb hC₀2 hC₁2 hcW_pos hcW_le hB₀1 hC₂2 hB₀_y hB₀_V rfl rfl hN₀_C₀
      hN₀_lam hscale h2step h3step hbox hN₁ hN₂ hN_eps hN_G hN_J param hM1 hm_odd hh_ge hcop
      hρ_lo hgap hsmall hM hq hD hDg hx₀
  · exact mixedRuler_complete hd E hb hC₀2 hC₁2 hcW_pos hcW_le hN₀_C₀ hN₀_lam
      hscale h2step param hM1 hm_odd hh_ge hρ_pos hρ_hi
      hqβ hD hDg hroot

/-- **The mixed-ruler compiler.** For a kernel with an expansion in dimension at least two,
existence of a positive integral root is equivalent to a negative reading on `b + 4` labels.
The degree bound is independent of the kernel and includes constant input polynomials. -/
theorem exists_compiler {d b g : ℕ} {K : Site d → ℝ}
    (hd : 2 ≤ d) (E : KernelExpansion d K) (hb : 1 ≤ b) :
    ∃ F : PolyList ℕ → PolyList (ℕ × ℕ), Computable F ∧
      ∀ P : PolyList ℕ, P.UsesOnly {i | i < b} → P.degree ≤ g →
        UsesLabels (b + 4) (F P) ∧ (F P).degree ≤ b + 2 * max g 3 + 4 ∧
          ((∃ x, (F P).eval (pairReadingK K x) < 0) ↔ P.HasPosRoot) := by
  obtain ⟨param, hparam⟩ := exists_param_iff (g := g) hd E hb
  refine ⟨mixedRulerPoly param b g,
    (primrec_mixedRulerPoly (Primrec.const param) (Primrec.const b) (Primrec.const g)
      Primrec.id).to_comp, fun P hP hPg => ?_⟩
  exact ⟨usesLabels_mixedRulerPoly param b g hP, degree_mixedRulerPoly_le param b g hPg,
    hparam P hP hPg⟩

end Percolation.Lattice.MixedRuler
