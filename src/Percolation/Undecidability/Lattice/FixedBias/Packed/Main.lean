/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Lattice.FixedBias.Packed.Computable
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Parameters
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Rigidity.Main
public import Percolation.Undecidability.Lattice.FixedBias.Packed.SignForcing
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Sound.Bounds
public import Percolation.Undecidability.Lattice.FixedBias.Packed.Sound.Main

/-!
# A bounded-degree compiler for packed stations

Choose a single finite certificate by ruling out false positives at every precision.
Clearing the rational tests gives the computable compiler for a fixed kernel.

Outline: `GUIDE.md` §10.17.
-/

@[expose] public section

open Filter Finset PosetLaws
open scoped Topology

namespace Percolation.Lattice.Packed

variable {d : ℕ} {K : Site d → ℝ}

/-- One rational certificate works for all polynomials of the specified arity and degree.
If every precision gave a false positive, the corresponding sequence of accepted placements
would have a rigid subsequence on which the integer rounding test succeeds. -/
theorem exists_packedParam_sound (hd : 2 ≤ d) (E : KernelExpansion d K)
    {r b g : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d) (hcase : r = d ∨ r = 2) (hb : 1 ≤ b) (hg : 1 ≤ g) :
    ∃ param : PackedParam,
      (∀ P : PolyList ℕ, P.UsesOnly {i | i < b} → P.degree ≤ g →
        ∀ x : ℕ → Site d, Accepts (packedTests param d r b g P) (pairReadingK K x) →
          P.HasPosRoot) ∧
      (∀ P : PolyList ℕ, P.UsesOnly {i | i < b} → P.degree ≤ g →
        P.HasPosRoot →
        ∃ x : ℕ → Site d, Accepts (packedTests param d r b g P) (pairReadingK K x)) := by
  obtain ⟨C, l, L, param, hC1, hl1, hL1, hmono, hp_fields, hρ_lo, hρ_hi, hunit, hratio, hdiag,
    hbox, hcomplete⟩ := exists_packedParam_seq hd E hr hrd hcase (g := g) hb
  by_contra hno
  push Not at hno
  have hbad : ∀ m : ℕ, ∃ (P : PolyList ℕ) (x : ℕ → Site d),
      P.UsesOnly {i | i < b} ∧ P.degree ≤ g ∧
      Accepts (packedTests (param m) d r b g P) (pairReadingK K x) ∧ ¬P.HasPosRoot := fun m => by
    have h1 := hno (param m)
    have hns : ¬(∀ P : PolyList ℕ, P.UsesOnly {i | i < b} → P.degree ≤ g →
        ∀ x : ℕ → Site d, Accepts (packedTests (param m) d r b g P) (pairReadingK K x) →
          P.HasPosRoot) := fun hsound => by
      obtain ⟨P, hPu, hPd, hroot, hno_x⟩ := h1 hsound
      obtain ⟨x, hx⟩ := hcomplete m P hPu hPd hroot
      exact hno_x x hx
    push Not at hns
    obtain ⟨P, hPu, hPd, x, hacc, hnot⟩ := hns
    exact ⟨P, x, hPu, hPd, hacc, hnot⟩
  choose P x hPu hPd hacc hnot_root using hbad
  have hprec : Tendsto (fun m => ((param m).prec : ℝ)) atTop atTop := by
    have h : (fun m : ℕ => ((param m).prec : ℝ)) = fun m : ℕ => (m : ℝ) + 1 := by
      ext m; rw [(hp_fields m).1]; simp
    rw [h]; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨φ, σ, ε, hφ_mono, hstep', hstepStar', ht_top, hy_lim, hs_lim, hzero_all, hzero_star,
    hoff_all⟩ :=
    exists_rigid_subseq hd E hr hrd hcase hC1 hprec (fun m => (hp_fields m).2.1)
      (fun m => (hp_fields m).2.2.2.2) hρ_lo hρ_hi hunit hratio hdiag
      (fun m => accepts_rigidity_prefix_of_packed (hacc m))
  let x' : ℕ → ℕ → Site d := fun n u => Lattice.signedPerm σ ε (x (φ n) u - x (φ n) 0)
  let lam : ℝ := E.norm (Pi.single (axis₀ hd) 1)
  let t : ℕ → ℝ := fun n => -Real.log (K (x' n (yLabel 0))) / lam
  set c0 : ℝ := iteratedFDeriv ℝ 2 E.norm (Pi.single (axis₀ hd) 1 - Pi.single (axis₁ hd) 1)
    ![Pi.single (axis₀ hd) 1, Pi.single (axis₁ hd) 1]
  change ∀ n (i : Fin r), x' n (zLabel r i.val) - x' n (yLabel (basePerm r i.val)) =
    step (i.castLE hrd) at hstep'
  change Tendsto t atTop atTop at ht_top
  change ∀ i : Fin r, Tendsto (fun n => (t n)⁻¹ • (fun j => (x' n (yLabel i.val) j : ℝ)))
    atTop (𝓝 (Pi.single (i.castLE hrd) 1)) at hy_lim
  change Tendsto (fun n => t n * (sForm r).eval (pairReadingK K (x' n))) atTop (𝓝 c0) at hs_lim
  change ∀ᶠ n in atTop, ∀ i : Fin r, x' n (yLabel (basePerm r i.val)) (i.castLE hrd) = 0
    at hzero_all
  change ∀ᶠ n in atTop, ∀ i j : Fin r, j.val ≠ i.val → j.val ≠ basePerm r i.val →
    |(x' n (yLabel j.val) (i.castLE hrd) : ℝ)| ≤ 40 * E.scale * (C : ℝ) * c0 + 1 at hoff_all
  have ⟨hlam_pos, _, _, _, hc0_pos⟩ := calibration_bounds hd E
  have hx'0 : ∀ n, x' n 0 = 0 := fun n => by simp [x']
  have hacc' : ∀ n, Accepts (packedTests (param (φ n)) d r b g (P (φ n)))
      (pairReadingK K (x' n)) := fun n => by
    rw [pairReadingK_translate_signedPerm E σ ε (x (φ n))]; exact hacc (φ n)
  have hextract := fun n =>
    accepts_scale_arith_sign_extract E hr (hPu (φ n)) (hPd (φ n)) (hx'0 n) (hacc' n)
  set CX : ℝ := (|Real.log (2 * E.decayConst / c0)| + 1) / lam
  have hCX_nn : 0 ≤ CX := by positivity
  have hscale_bds := bounds_of_scale_test hd E (param := param ∘ φ) (P := P ∘ φ) ht_top hs_lim
    (fun n => by dsimp only [Function.comp_apply]; rw [(hp_fields (φ n)).1]; omega)
    (fun n => (hextract n).2.1)
  have halign_all : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ j : Fin r,
      0 < x' n (yLabel j.val) (j.castLE hrd) ∧
      ‖((x' n (yLabel j.val) (j.castLE hrd) : ℝ))⁻¹ •
          (fun a => (x' n (yLabel j.val) a : ℝ)) - Pi.single (j.castLE hrd) 1‖ ≤
        M * (t n) ^ (-(1 / 4 : ℝ)) := by
    by_cases hrd_eq : r = d
    · set Boff : ℝ := 40 * E.scale * (C : ℝ) * c0 + 1
      have hBoff_pos : 0 < Boff := by
        have hsc := E.scale_pos; have hCp : (0 : ℝ) < C := Nat.cast_pos.2 (by omega)
        have h1 : 0 < 40 * E.scale * (C : ℝ) * c0 := by positivity
        dsimp only [Boff]; linarith
      refine ⟨2 * Boff, by positivity, ?_⟩
      have hball_all : ∀ᶠ n in atTop, ∀ j : Fin r,
          ‖(t n)⁻¹ • (fun a => (x' n (yLabel j.val) a : ℝ)) -
            Pi.single (j.castLE hrd) 1‖ < 1 / 2 :=
        (Set.finite_univ.eventually_all.2 fun j _ =>
          (hy_lim j).eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))).mono
          fun n hn j => by simpa only [Metric.mem_ball, dist_eq_norm] using hn j (Set.mem_univ j)
      filter_upwards [ht_top.eventually_ge_atTop 1, hball_all, hzero_all, hoff_all]
        with n ht1 hball hzero hoff j
      have htp : 0 < t n := by linarith
      have hj_lo : t n / 2 < (x' n (yLabel j.val) (j.castLE hrd) : ℝ) := by
        have h1 := (norm_le_pi_norm _ (j.castLE hrd)).trans_lt (hball j)
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Real.norm_eq_abs]
          at h1
        have := mul_lt_mul_of_pos_left (abs_lt.1 h1).1 htp
        rw [mul_sub, mul_inv_cancel_left₀ htp.ne'] at this; linarith
      have hjp : 0 < x' n (yLabel j.val) (j.castLE hrd) := by
        exact_mod_cast (by linarith : (0 : ℝ) < (x' n (yLabel j.val) (j.castLE hrd) : ℝ))
      refine ⟨hjp, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_⟩
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      by_cases haj : a = (j.castLE hrd)
      · subst haj
        rw [Pi.single_eq_same, inv_mul_cancel₀ (by linarith), sub_self, abs_zero]; positivity
      · rw [Pi.single_eq_of_ne haj, sub_zero, abs_mul,
          abs_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < x' n (yLabel j.val) (j.castLE hrd))),
          inv_mul_eq_div]
        let ai : Fin r := ⟨a.val, by omega⟩
        have hja : j.val ≠ ai.val := fun h => haj (Fin.ext h.symm)
        have ha_bd : |(x' n (yLabel j.val) a : ℝ)| ≤ Boff := by
          by_cases hjb : j.val = basePerm r ai.val
          · have hz := hzero ai; rw [← hjb] at hz
            have heq : ((ai.castLE hrd) : Fin d) = a := Fin.ext rfl
            rw [heq] at hz; rw [hz, Int.cast_zero, abs_zero]; positivity
          · have h1 := hoff ai j hja hjb
            have heq : ((ai.castLE hrd) : Fin d) = a := Fin.ext rfl
            rwa [heq] at h1
        have ht_rpow : (t n)⁻¹ ≤ (t n) ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
        calc |(x' n (yLabel j.val) a : ℝ)| / (x' n (yLabel j.val) (j.castLE hrd) : ℝ)
            ≤ Boff / (t n / 2) := div_le_div₀ (by positivity) ha_bd (by positivity) hj_lo.le
          _ = 2 * Boff * (t n)⁻¹ := by ring
          _ ≤ 2 * Boff * (t n) ^ (-(1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left ht_rpow (by positivity)
    · have hr2 : r = 2 := hcase.resolve_left hrd_eq
      subst hr2
      exact alignment_of_box_tests hd E (by omega) hL1 hmono (param := param ∘ φ)
        (hprec.comp hφ_mono.tendsto_atTop) (fun n => (hp_fields (φ n)).2.2.2.1)
        ((hbox (by omega)).comp hφ_mono.tendsto_atTop) hx'0 (fun n => (hacc' n).left.left.right)
        hstep' ht_top hy_lim hs_lim hzero_all
  obtain ⟨M, hM, halign⟩ := halign_all
  have hdiv_lt := div_lt_numMarks (b := b) (by omega : 0 < r)
  have hpos_all : ∀ᶠ n in atTop, ∀ s < b,
      1 ≤ x' n (markLabel d r (s / r)) ⟨s % r, (Nat.mod_lt s (by omega)).trans_le hrd⟩ := by
    have hpos_s : ∀ s : Fin b, ∀ᶠ n in atTop,
        1 ≤ x' n (markLabel d r (s.val / r))
          ⟨s.val % r, (Nat.mod_lt s.val (by omega)).trans_le hrd⟩ := fun s => by
      let j : Fin r := ⟨s.val % r, Nat.mod_lt s.val (by omega)⟩
      exact eventually_pos_of_sign_test E hl1 hM hCX_nn ht_top (hy_lim j)
        (halign.mono fun n hn => hn j)
        (hscale_bds.mono fun n hn => hn.2 (s.val / r) (hdiv_lt s.val s.isLt))
        (Eventually.of_forall fun n => by
          have h1 := (hextract n).1 s.val s.isLt
          rwa [(hp_fields (φ n)).2.2.1] at h1)
    exact (Set.finite_univ.eventually_all.2 fun s _ => hpos_s s).mono fun n hn s hs =>
      hn ⟨s, hs⟩ (Set.mem_univ _)
  exact not_forall_accepted_without_root hd E hr hrd hg hc0_pos hCX_nn
    (fun n => hPu (φ n)) (fun n => hPd (φ n)) (fun n => hnot_root (φ n)) hx'0 hstep' ht_top hy_lim
    hzero_all hscale_bds hpos_all (fun n => (hextract n).2.2)

/-- A fixed expansion admits a computable bounded-degree compiler. Its input is an integer
polynomial in `b` unknowns of degree at most `g`. A negative reading exists exactly when
the input has a positive integral zero. -/
theorem exists_compiler {d b g : ℕ} {K : Site d → ℝ}
    (hd : 2 ≤ d) (E : KernelExpansion d K) (hb : 1 ≤ b) (hg : 1 ≤ g) :
    ∃ (D : ℕ) (F : PolyList ℕ → PolyList (ℕ × ℕ)), Computable F ∧
      ∀ P : PolyList ℕ, P.UsesOnly {i | i < b} → P.degree ≤ g →
        UsesLabels (if d = 2 then 5 + (b + 1) / 2 else if d = 3 then 8 + (b + 2) / 3
          else 7 + (b + 1) / 2) (F P) ∧ (F P).degree ≤ D ∧
          ((∃ x, (F P).eval (pairReadingK K x) < 0) ↔ P.HasPosRoot) := by
  let r := stationRank d
  obtain ⟨hr, hrd, hcase⟩ := stationRank_bounds hd
  rw [← labelCount_stationRank hd]
  obtain ⟨param, hsound, hcomp⟩ := exists_packedParam_sound hd E hr hrd hcase hb hg
  refine ⟨packedDegree param d r b g, packedPoly param d r b g,
    (primrec_packedPoly (Primrec.const param) (Primrec.const d) (Primrec.const r)
      (Primrec.const b) (Primrec.const g) Primrec.id).to_comp,
    fun P hP hgP => ⟨usesLabels_packedPoly param hr hP,
      degree_packedPoly_le param d r b g hP hgP, ?_⟩⟩
  simp only [packedPoly, eval_testPoly_neg_iff]
  exact ⟨fun ⟨x, hx⟩ => hsound P hP hgP x hx, hcomp P hP hgP⟩

end Percolation.Lattice.Packed
