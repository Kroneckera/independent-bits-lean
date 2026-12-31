/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Convex.Mul
public import Percolation.Tools.Convolution.Basic

/-!
# Renewal equations with a height

Outline: `GUIDE.md` §1.15.

Kernels live on `ℕ × G`: the first component is a height, the second one a transverse
displacement in an additive group. A renewal equation is `F = w + f ⋆ᵣ₊ F` with `0 ≤ f` and `f = 0`
at height `0`, so that the values of `F` at height `n` are determined by the lower ones.

* `Percolation.Renewal.summable_norm_of_eq_add_conv`: if `∑ f < 1` and `w` is absolutely summable,
  so is `F`.
* `Percolation.Renewal.summable_pow_mul_norm_of_eq_add_conv`: the same with the weight `x ^ n`.
* `Percolation.Renewal.tsum_le_one_of_eq_add_conv` and
  `Percolation.Renewal.one_le_tsum_of_eq_add_conv`: the critical mass. If a nonnegative solution
  is summable against `x ^ n` for every `x < 1`, then `∑ f ≤ 1`; if it does not decay
  exponentially, then `1 ≤ ∑ f`.
* `Percolation.Renewal.eq_add_conv_of_two_step`: the two equations `F = D + E ⋆ᵣ₊ H`,
  `H = P + f ⋆ᵣ₊ H` give `F = (D - f ⋆ᵣ₊ D + E ⋆ᵣ₊ P) + f ⋆ᵣ₊ F`.
-/

@[expose] public section

open DiscreteConvolution

namespace Percolation.Renewal

variable {G : Type*} [AddCommGroup G]

section Summable

variable {f w F : ℕ × G → ℝ}

/-- At heights below `N + 1` a solution of the renewal equation only sees its values at heights
below `N`. -/
private theorem conv_truncate (hf : ∀ y, f (0, y) = 0) {N : ℕ} {v : ℕ × G} (hv : v.1 < N + 1) :
    (f ⋆ᵣ₊ F) v = (f ⋆ᵣ₊ fun u => if u.1 < N then F u else 0) v := by
  simp only [addRingConvolution_apply]
  refine tsum_congr fun ⟨⟨⟨k, y⟩, l, z⟩, h⟩ => ?_
  have hkl : k + l = v.1 := congrArg Prod.fst (mem_addFiber.1 h)
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [hf y]
  · have hl : l < N := by omega
    simp [hl]

/-- **A subcritical renewal equation has an absolutely summable solution**: if `0 ≤ f`, `f = 0` at
height `0`, `∑ f < 1`, and `w` is absolutely summable, then so is `F = w + f ⋆ᵣ₊ F`. -/
theorem summable_norm_of_eq_add_conv (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ y, f (0, y) = 0)
    (hf : Summable f) (hlt : ∑' v, f v < 1) (hw : Summable fun v => ‖w v‖)
    (hF : F = w + f ⋆ᵣ₊ F) : Summable fun v => ‖F v‖ := by
  have hfn : Summable fun v => ‖f v‖ := hf.abs
  let T : ℕ → ℕ × G → ℝ := fun N u => if u.1 < N then F u else 0
  have hT : ∀ N v, v.1 < N + 1 → F v = w v + (f ⋆ᵣ₊ T N) v := fun N v hv => by
    conv_lhs => rw [hF]
    rw [Pi.add_apply, conv_truncate hf1 hv]
  -- the truncations are absolutely summable
  have hTs : ∀ N, Summable fun v => ‖T N v‖ := by
    intro N
    induction N with
    | zero => simp [T]
    | succ N ih =>
      refine (hw.add (summable_norm_addRingConvolution hfn ih)).of_nonneg_of_le
        (fun v => norm_nonneg _) fun v => ?_
      by_cases hv : v.1 < N + 1
      · simp only [T, hv, ite_true]
        rw [hT N v hv]
        exact norm_add_le _ _
      · simp only [T, hv, ite_false, norm_zero]
        positivity
  -- and their masses are bounded
  have hmass : ∀ N, ∑' v, ‖T N v‖ ≤ (∑' v, ‖w v‖) / (1 - ∑' v, f v) := by
    intro N
    have hc := hasSum_addRingConvolution (g := fun v => ‖T N v‖) hfn (by simpa using hTs N)
    have hle : ∑' v, ‖T N v‖ ≤ (∑' v, ‖w v‖) + (∑' v, f v) * ∑' v, ‖T N v‖ := by
      rw [← hc.tsum_eq, ← hw.tsum_add hc.summable]
      refine (hTs N).tsum_le_tsum (fun v => ?_) (hw.add hc.summable)
      by_cases hv : v.1 < N
      · have h1 : T N v = F v := ite_eq_left hv
        rw [h1, hT N v (by omega)]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        simp only [addRingConvolution_apply]
        refine (norm_tsum_le_tsum_norm (summable_norm_addFiber hfn (hTs N) v)).trans_eq ?_
        exact tsum_congr fun ab => by rw [norm_mul, Real.norm_of_nonneg (hf0 _)]
      · have h1 : T N v = 0 := ite_eq_right hv
        rw [h1, norm_zero]
        refine add_nonneg (norm_nonneg _) (tsum_nonneg fun ab => ?_)
        exact mul_nonneg (hf0 _) (norm_nonneg _)
    rw [le_div_iff₀ (sub_pos.2 hlt)]
    linarith
  refine summable_of_sum_le (c := (∑' v, ‖w v‖) / (1 - ∑' v, f v)) (fun v => norm_nonneg _)
    fun s => ?_
  refine le_trans ?_ (hmass (s.sup Prod.fst + 1))
  refine le_trans (Finset.sum_le_sum fun v hv => ?_)
    ((hTs (s.sup Prod.fst + 1)).sum_le_tsum s fun v _ => norm_nonneg _)
  have hlt : v.1 < s.sup Prod.fst + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hv)
  simp only [T, hlt, ite_true, le_refl]

/-- The weight `x ^ n` on `ℕ × G` is multiplicative. -/
theorem pow_fst_add (x : ℝ) (a b : ℕ × G) : x ^ (a + b).1 = x ^ a.1 * x ^ b.1 := by
  rw [Prod.fst_add, pow_add]

/-- Tilting a renewal equation by `x ^ n`. -/
theorem pow_mul_eq_add_conv (x : ℝ) (hF : F = w + f ⋆ᵣ₊ F) :
    (fun v : ℕ × G => x ^ v.1 * F v) = (fun v => x ^ v.1 * w v) +
      (fun v => x ^ v.1 * f v) ⋆ᵣ₊ fun v => x ^ v.1 * F v := by
  have h := mul_addRingConvolution (φ := fun v : ℕ × G => x ^ v.1) (pow_fst_add x) f F
  ext v
  have hv := congrFun h v
  simp only [Pi.mul_apply] at hv
  conv_lhs => rw [hF]
  rw [Pi.add_apply, mul_add, hv]
  rfl

/-- The solution of a renewal equation is summable against `x ^ n` whenever `∑ x ^ n f < 1` and `w`
is absolutely summable against `x ^ n`. -/
theorem summable_pow_mul_norm_of_eq_add_conv {x : ℝ} (hx : 0 ≤ x) (hf0 : ∀ v, 0 ≤ f v)
    (hf1 : ∀ y, f (0, y) = 0) (hf : Summable fun v => x ^ v.1 * f v)
    (hlt : ∑' v, x ^ v.1 * f v < 1) (hw : Summable fun v => x ^ v.1 * ‖w v‖)
    (hF : F = w + f ⋆ᵣ₊ F) : Summable fun v => x ^ v.1 * ‖F v‖ := by
  have hnorm : ∀ (g : ℕ × G → ℝ) v, ‖x ^ v.1 * g v‖ = x ^ v.1 * ‖g v‖ := fun g v => by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hx _)]
  have h := summable_norm_of_eq_add_conv (fun v => mul_nonneg (pow_nonneg hx _) (hf0 v))
    (fun y => by simp [hf1 y]) hf hlt (by simpa only [hnorm] using hw)
    (pow_mul_eq_add_conv x hF)
  simpa only [hnorm] using h

end Summable

section CriticalMass

variable {f P H D E F : ℕ × G → ℝ}

/-- If the renewal equation `H = P + f ⋆ᵣ₊ H` has a nonnegative solution which is summable against
`x ^ n` for every `x < 1`, and `P` has positive mass, then `∑ f ≤ 1`. -/
theorem tsum_le_one_of_eq_add_conv (hf0 : ∀ v, 0 ≤ f v) (hf : Summable f) (hP0 : ∀ v, 0 ≤ P v)
    (hP : Summable P) (hPpos : ∃ v, 0 < P v) (hH0 : ∀ v, 0 ≤ H v)
    (hH : ∀ x : ℝ, 0 < x → x < 1 → Summable fun v => x ^ v.1 * H v) (hR : H = P + f ⋆ᵣ₊ H) :
    ∑' v, f v ≤ 1 := by
  have hle : ∀ x : ℝ, 0 < x → x < 1 → ∀ s : Finset (ℕ × G), ∑ v ∈ s, x ^ v.1 * f v ≤ 1 := by
    intro x hx hx1 s
    have hle1 : ∀ v : ℕ × G, x ^ v.1 ≤ 1 := fun v => pow_le_one₀ hx.le hx1.le
    have hfs : Summable fun v => x ^ v.1 * f v :=
      hf.of_nonneg_of_le (fun v => mul_nonneg (pow_nonneg hx.le _) (hf0 v))
        fun v => mul_le_of_le_one_left (hf0 v) (hle1 v)
    have hPs : Summable fun v => x ^ v.1 * P v :=
      hP.of_nonneg_of_le (fun v => mul_nonneg (pow_nonneg hx.le _) (hP0 v))
        fun v => mul_le_of_le_one_left (hP0 v) (hle1 v)
    have hHs := hH x hx hx1
    have hc := hasSum_addRingConvolution (f := fun v => x ^ v.1 * f v)
      (g := fun v => x ^ v.1 * H v) hfs.abs hHs.abs
    have heq : ∑' v, x ^ v.1 * H v =
        ∑' v, x ^ v.1 * P v + (∑' v, x ^ v.1 * f v) * ∑' v, x ^ v.1 * H v := by
      conv_lhs => rw [pow_mul_eq_add_conv x hR]
      rw [← hc.tsum_eq]
      exact hPs.tsum_add hc.summable
    obtain ⟨v₀, hv₀⟩ := hPpos
    have hp : 0 < ∑' v, x ^ v.1 * P v :=
      hPs.tsum_pos (fun v => mul_nonneg (pow_nonneg hx.le _) (hP0 v)) v₀
        (mul_pos (pow_pos hx _) hv₀)
    have hh : 0 ≤ ∑' v, x ^ v.1 * H v :=
      tsum_nonneg fun v => mul_nonneg (pow_nonneg hx.le _) (hH0 v)
    refine (hfs.sum_le_tsum s fun v _ => mul_nonneg (pow_nonneg hx.le _) (hf0 v)).trans ?_
    by_contra! hlt
    linarith [mul_le_mul_of_nonneg_right hlt.le hh]
  refine hf.tsum_le_of_sum_le fun s => ?_
  have hcont : Continuous fun x : ℝ => ∑ v ∈ s, x ^ v.1 * f v := by fun_prop
  have hmem : (1 : ℝ) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo one_ne_zero.symm]
    exact ⟨zero_le_one, le_rfl⟩
  have h1 := closure_minimal (s := Set.Ioo (0 : ℝ) 1) (fun x hx => hle x hx.1 hx.2 s)
    (isClosed_le hcont continuous_const) hmem
  simpa using h1

omit [AddCommGroup G] in
/-- If `∑ f < 1` and `f` has an exponential moment, then some exponential moment of `f` is still
smaller than `1`. -/
theorem exists_one_lt_tsum_pow_mul_lt_one (hf0 : ∀ v, 0 ≤ f v) (hlt : ∑' v, f v < 1) {r : ℝ}
    (hr : 1 < r) (hf : Summable fun v => r ^ v.1 * f v) :
    ∃ x, 1 < x ∧ x ≤ r ∧ (Summable fun v => x ^ v.1 * f v) ∧ ∑' v, x ^ v.1 * f v < 1 := by
  have hf' : Summable f := hf.of_nonneg_of_le hf0 fun v =>
    le_mul_of_one_le_left (hf0 v) (one_le_pow₀ hr.le)
  set a := ∑' v, f v
  set b := ∑' v, r ^ v.1 * f v
  have ha : 0 ≤ a := tsum_nonneg hf0
  have hb : 0 ≤ b := tsum_nonneg fun v => mul_nonneg (by positivity) (hf0 v)
  -- by convexity `x ^ n ≤ (1 - t) + t * r ^ n` at `x = (1 - t) + t * r`
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ (1 - t) * a + t * b < 1 := by
    have hpos : 0 < 1 - a + b + 1 := by linarith
    have ht0 : 0 < (1 - a) / (1 - a + b + 1) := div_pos (sub_pos.2 hlt) hpos
    refine ⟨_, ht0, (div_le_one hpos).2 (by linarith), ?_⟩
    linarith [div_mul_cancel₀ (1 - a) hpos.ne']
  have hr0 : 0 < r - 1 := sub_pos.2 hr
  have hx1 : 1 < 1 - t + t * r := by linarith [mul_pos ht0 hr0]
  have hxr : 1 - t + t * r ≤ r := by linarith [mul_le_of_le_one_left hr0.le ht1]
  have hle : ∀ v : ℕ × G, (1 - t + t * r) ^ v.1 * f v ≤ (1 - t) * f v + t * (r ^ v.1 * f v) := by
    intro v
    have h := (convexOn_pow v.1).2 (x := (1 : ℝ)) (y := r) (Set.mem_Ici.2 zero_le_one)
      (Set.mem_Ici.2 (by linarith)) (sub_nonneg.2 ht1) ht0.le (by ring)
    simp only [smul_eq_mul, mul_one, one_pow] at h
    calc _ ≤ (1 - t + t * r ^ v.1) * f v := mul_le_mul_of_nonneg_right h (hf0 v)
      _ = _ := by ring
  have hs := (hf'.mul_left (1 - t)).add (hf.mul_left t)
  have hsum : Summable fun v => (1 - t + t * r) ^ v.1 * f v :=
    hs.of_nonneg_of_le (fun v => mul_nonneg (pow_nonneg (by linarith) _) (hf0 v)) hle
  refine ⟨1 - t + t * r, hx1, hxr, hsum, lt_of_le_of_lt ?_ ht⟩
  refine (hsum.tsum_le_tsum hle hs).trans_eq ?_
  rw [(hf'.mul_left _).tsum_add (hf.mul_left _), tsum_mul_left, tsum_mul_left]

/-- If `F = D + E ⋆ᵣ₊ H`, `H = P + f ⋆ᵣ₊ H`, all kernels have an exponential moment, and `F` does
not decay exponentially, then `1 ≤ ∑ f`. -/
theorem one_le_tsum_of_eq_add_conv (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ y, f (0, y) = 0) {r : ℝ}
    (hr : 1 < r) (hf : Summable fun v => r ^ v.1 * f v) (hP : Summable fun v => r ^ v.1 * ‖P v‖)
    (hE : Summable fun v => r ^ v.1 * ‖E v‖) (hD : Summable fun v => r ^ v.1 * ‖D v‖)
    (hR : H = P + f ⋆ᵣ₊ H) (hF : F = D + E ⋆ᵣ₊ H)
    (hdecay : ∀ x : ℝ, 1 < x → ¬ BddAbove (Set.range fun v => x ^ v.1 * F v)) :
    1 ≤ ∑' v, f v := by
  by_contra! hlt
  obtain ⟨x, hx1, hxr, hfx, hltx⟩ := exists_one_lt_tsum_pow_mul_lt_one hf0 hlt hr hf
  have hx : 0 ≤ x := by linarith
  have hmono : ∀ {g : ℕ × G → ℝ}, (Summable fun v => r ^ v.1 * ‖g v‖) →
      Summable fun v => x ^ v.1 * ‖g v‖ := fun {g} hg =>
    hg.of_nonneg_of_le (fun v => by positivity) fun v => by gcongr
  have hnorm : ∀ (g : ℕ × G → ℝ) v, ‖x ^ v.1 * g v‖ = x ^ v.1 * ‖g v‖ := fun g v => by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hx _)]
  have hHx := summable_pow_mul_norm_of_eq_add_conv hx hf0 hf1 hfx hltx (hmono hP) hR
  have hFx : Summable fun v => ‖x ^ v.1 * F v‖ := by
    have hc := summable_norm_addRingConvolution (f := fun v => x ^ v.1 * E v)
      (g := fun v => x ^ v.1 * H v) (by simpa only [hnorm] using hmono hE)
      (by simpa only [hnorm] using hHx)
    refine ((hmono hD).add hc).of_nonneg_of_le (fun v => norm_nonneg _) fun v => ?_
    have hv := congrFun (mul_addRingConvolution (φ := fun v : ℕ × G => x ^ v.1)
      (pow_fst_add x) E H) v
    simp only [Pi.mul_apply] at hv
    rw [hF, Pi.add_apply, mul_add, hv, ← hnorm]
    exact norm_add_le _ _
  refine hdecay x hx1 ⟨∑' v, ‖x ^ v.1 * F v‖, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact (le_abs_self _).trans (hFx.le_tsum v fun u _ => norm_nonneg _)

end CriticalMass

section TwoStep

variable {f P H D E F : ℕ × G → ℝ}

/-- The two-step reduction for absolutely summable kernels. -/
private theorem eq_add_conv_of_two_step_aux (hf : Summable fun v => ‖f v‖)
    (hP : Summable fun v => ‖P v‖) (hE : Summable fun v => ‖E v‖) (hD : Summable fun v => ‖D v‖)
    (hH : Summable fun v => ‖H v‖) (hR : H = P + f ⋆ᵣ₊ H) (hF : F = D + E ⋆ᵣ₊ H) :
    F = (D - f ⋆ᵣ₊ D + E ⋆ᵣ₊ P) + f ⋆ᵣ₊ F := by
  have hex : ∀ {g h : ℕ × G → ℝ}, (Summable fun v => ‖g v‖) → (Summable fun v => ‖h v‖) →
      AddConvolutionExists (.mul ℕ ℝ) g h := fun hg hh v => (summable_norm_addFiber hg hh v).of_norm
  have h1 : f ⋆ᵣ₊ F = f ⋆ᵣ₊ D + E ⋆ᵣ₊ (f ⋆ᵣ₊ H) := by
    rw [hF, addRingConvolution_add _ _ _ (hex hf hD)
      (hex hf (summable_norm_addRingConvolution hE hH)), ← addRingConvolution_assoc hf hE hH,
      addRingConvolution_comm f E, addRingConvolution_assoc hE hf hH]
  have h2 : E ⋆ᵣ₊ H = E ⋆ᵣ₊ P + E ⋆ᵣ₊ (f ⋆ᵣ₊ H) := by
    conv_lhs => rw [hR]
    exact addRingConvolution_add _ _ _ (hex hE hP)
      (hex hE (summable_norm_addRingConvolution hf hH))
  rw [h1, hF, h2]
  abel

/-- **Reduction to one renewal equation.** If `F = D + E ⋆ᵣ₊ H` and `H = P + f ⋆ᵣ₊ H` with
`0 ≤ f`, `f = 0` at height `0` and `∑ f ≤ 1`, then `F` solves the renewal equation with the same
kernel `f` and the inhomogeneity `D - f ⋆ᵣ₊ D + E ⋆ᵣ₊ P`. No summability of `F` or `H` is
assumed. -/
theorem eq_add_conv_of_two_step (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ y, f (0, y) = 0)
    (hf : Summable f) (hle : ∑' v, f v ≤ 1) (hP : Summable fun v => ‖P v‖)
    (hE : Summable fun v => ‖E v‖) (hD : Summable fun v => ‖D v‖) (hR : H = P + f ⋆ᵣ₊ H)
    (hF : F = D + E ⋆ᵣ₊ H) : F = (D - f ⋆ᵣ₊ D + E ⋆ᵣ₊ P) + f ⋆ᵣ₊ F := by
  -- tilt by `2⁻¹ ^ n`, which makes `H` absolutely summable
  let φ : ℕ × G → ℝ := fun v => 2⁻¹ ^ v.1
  have hφ0 : ∀ v, 0 < φ v := fun v => by positivity
  have hφ : ∀ g h : ℕ × G → ℝ, φ * (g ⋆ᵣ₊ h) = (φ * g) ⋆ᵣ₊ (φ * h) :=
    mul_addRingConvolution (pow_fst_add 2⁻¹)
  have hsum : ∀ {g : ℕ × G → ℝ}, (Summable fun v => ‖g v‖) → Summable fun v => ‖(φ * g) v‖ :=
    fun {g} hg => hg.of_nonneg_of_le (fun v => norm_nonneg _) fun v => by
      rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (hφ0 v).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hfle : ∀ v, φ v * f v ≤ 2⁻¹ * f v := fun ⟨n, y⟩ => by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hf1 y]
    · exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (by norm_num) (by norm_num) hn.ne')
        (hf0 _)
  have hfs : Summable fun v => φ v * f v :=
    (hf.mul_left 2⁻¹).of_nonneg_of_le (fun v => mul_nonneg (hφ0 v).le (hf0 v)) hfle
  have hlt : ∑' v, φ v * f v < 1 := by
    refine (hfs.tsum_le_tsum hfle (hf.mul_left _)).trans_lt ?_
    rw [tsum_mul_left]
    linarith
  have hRφ : φ * H = φ * P + (φ * f) ⋆ᵣ₊ (φ * H) := pow_mul_eq_add_conv 2⁻¹ hR
  have hHs : Summable fun v => ‖(φ * H) v‖ :=
    summable_norm_of_eq_add_conv (fun v => mul_nonneg (hφ0 v).le (hf0 v))
      (fun y => by simp [hf1 y]) hfs hlt (hsum hP) hRφ
  have hFφ : φ * F = φ * D + (φ * E) ⋆ᵣ₊ (φ * H) := by
    conv_lhs => rw [hF, mul_add, hφ]
  have h := eq_add_conv_of_two_step_aux (hsum hf.abs) (hsum hP) (hsum hE) (hsum hD) hHs hRφ hFφ
  rw [← hφ, ← hφ, ← hφ, ← mul_sub, ← mul_add, ← mul_add] at h
  ext v
  exact mul_left_cancel₀ (hφ0 v).ne' (congrFun h v)

end TwoStep

end Percolation.Renewal
