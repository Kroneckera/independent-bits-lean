/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Percolation.Tools.Analysis.Calculus.Segment

/-!
# Holomorphic functions near the real points of `ℂ ^ m`

Outline: `GUIDE.md` §12.14a. A holomorphic function on a ball around a real point restricts to the
real points of the ball. The iterated derivatives of its real and imaginary parts there are the real
and imaginary parts of its complex derivatives. So the derivatives of a function that is real at
real points are real, and bounds on complex derivatives carry over.

* `Percolation.Expansion.ofRealVec`: the inclusion of `ℝ ^ m` in `ℂ ^ m`, an isometry.
* `Percolation.Expansion.consCLM`: the continuous linear map `(z, b) ↦ (z, b₁, …, bₘ)`.
* `Percolation.Expansion.iteratedFDeriv_comp_ofRealVec`: the derivatives of `L ∘ f` at a real point,
  for a real linear form `L` on `ℂ`.
* `Percolation.Expansion.norm_sub_taylor_le`: the bound of the Taylor remainder on a segment.
-/

@[expose] public section

open Finset Metric Set

namespace Percolation.Expansion

variable {m : ℕ}

/-! ### Real points -/

/-- The vector of `ℂ ^ m` with the real coordinates `v`. -/
def ofRealVec (v : Fin m → ℝ) : Fin m → ℂ :=
  fun j => (v j : ℂ)

/-- The coordinates of a real point. -/
@[simp]
theorem ofRealVec_apply (v : Fin m → ℝ) (j : Fin m) : ofRealVec v j = (v j : ℂ) :=
  rfl

/-- The inclusion of the real points is an isometry. -/
@[simp]
theorem norm_ofRealVec (v : Fin m → ℝ) : ‖ofRealVec v‖ = ‖v‖ := by
  simp only [Pi.norm_def, ofRealVec, Complex.nnNorm_real]

/-- The inclusion of the real points as a continuous linear map over `ℝ`. -/
noncomputable def ofRealVecCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j)

/-- The values of the inclusion of the real points. -/
@[simp]
theorem ofRealVecCLM_apply (v : Fin m → ℝ) : ofRealVecCLM m v = ofRealVec v :=
  rfl

/-- The origin is a real point. -/
@[simp]
theorem ofRealVec_zero : ofRealVec (0 : Fin m → ℝ) = 0 :=
  map_zero (ofRealVecCLM m)

/-- The inclusion of the real points is additive. -/
theorem ofRealVec_add (u v : Fin m → ℝ) : ofRealVec (u + v) = ofRealVec u + ofRealVec v :=
  map_add (ofRealVecCLM m) u v

/-- The inclusion of the real points preserves differences. -/
theorem ofRealVec_sub (u v : Fin m → ℝ) : ofRealVec (u - v) = ofRealVec u - ofRealVec v :=
  map_sub (ofRealVecCLM m) u v

/-- The unit vectors are real points. -/
theorem ofRealVec_single (j : Fin m) : ofRealVec (Pi.single j 1) = Pi.single j 1 := by
  ext k
  rcases eq_or_ne k j with rfl | h <;> simp [*]

/-- Conjugation fixes the real points. -/
theorem star_ofRealVec (v : Fin m → ℝ) : star (ofRealVec v) = ofRealVec v := by
  ext j; simp

/-- A vector with real coordinates is the real point of its real parts. -/
theorem ofRealVec_re {b : Fin m → ℂ} (hb : ∀ j, (b j).im = 0) :
    ofRealVec (fun j => (b j).re) = b :=
  funext fun j => Complex.ext rfl (by simp [hb j])

/-- A vector is the sum of its real and imaginary parts. -/
theorem ofRealVec_re_add_I_smul_im (b : Fin m → ℂ) :
    ofRealVec (fun j => (b j).re) + Complex.I • ofRealVec (fun j => (b j).im) = b :=
  funext fun j => Complex.ext (by simp) (by simp)

/-- The real points of a ball around a real point form the real ball. -/
theorem ofRealVec_mem_ball_iff {u v : Fin m → ℝ} {r : ℝ} :
    ofRealVec u ∈ ball (ofRealVec v) r ↔ u ∈ ball v r := by
  rw [mem_ball_iff_norm, mem_ball_iff_norm, ← ofRealVec_sub, norm_ofRealVec]

/-- The square of the sup norm is at most the sum of the squares. -/
theorem norm_sq_le_sum_sq (u : Fin m → ℝ) : ‖u‖ ^ 2 ≤ ∑ j, u j ^ 2 := by
  have hS : 0 ≤ ∑ j, u j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg u) hS]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun k => u k ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ j))

/-! ### A distinguished first coordinate -/

/-- The sup norm of `(z, b₁, …, bₘ)` is bounded by a number that bounds both parts. -/
theorem norm_cons_le_iff {E : Type*} [SeminormedAddCommGroup E] {z : E} {b : Fin m → E} {r : ℝ}
    (hr : 0 ≤ r) : ‖(Fin.cons z b : Fin (m + 1) → E)‖ ≤ r ↔ ‖z‖ ≤ r ∧ ‖b‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr, pi_norm_le_iff_of_nonneg hr, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- A vector whose first coordinate is one does not vanish. -/
theorem cons_one_ne_zero (s : Fin m → ℝ) : (Fin.cons 1 s : Fin (m + 1) → ℝ) ≠ 0 := fun h =>
  one_ne_zero (congrFun h 0)

/-- The continuous linear map `(z, b) ↦ (z, b₁, …, bₘ)`. -/
noncomputable def consCLM (m : ℕ) : (ℂ × (Fin m → ℂ)) →L[ℂ] (Fin (m + 1) → ℂ) :=
  (Fin.consEquivL ℂ fun _ : Fin (m + 1) => ℂ).toContinuousLinearMap

/-- The values of `Percolation.Expansion.consCLM`. -/
@[simp]
theorem consCLM_apply (q : ℂ × (Fin m → ℂ)) : consCLM m q = Fin.cons q.1 q.2 :=
  rfl

/-- The continuous linear map `z ↦ (z, 0, …, 0)`. -/
noncomputable def consInlCLM (m : ℕ) : ℂ →L[ℂ] (Fin (m + 1) → ℂ) :=
  (consCLM m).comp (ContinuousLinearMap.inl ℂ ℂ (Fin m → ℂ))

/-- The values of `Percolation.Expansion.consInlCLM`. -/
theorem consInlCLM_apply (z : ℂ) : consInlCLM m z = Fin.cons z 0 :=
  rfl

/-- The continuous linear map `b ↦ (0, b₁, …, bₘ)`. -/
noncomputable def consInrCLM (m : ℕ) : (Fin m → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) :=
  (consCLM m).comp (ContinuousLinearMap.inr ℂ ℂ (Fin m → ℂ))

/-- The values of `Percolation.Expansion.consInrCLM`. -/
theorem consInrCLM_apply (b : Fin m → ℂ) : consInrCLM m b = Fin.cons 0 b :=
  rfl

/-- The inclusion of the first coordinate has norm at most one. -/
theorem norm_consInlCLM_le (m : ℕ) : ‖consInlCLM m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, consInlCLM_apply]
    exact (norm_cons_le_iff (norm_nonneg z)).2 ⟨le_rfl, by simp⟩

/-- The inclusion of the last coordinates has norm at most one. -/
theorem norm_consInrCLM_le (m : ℕ) : ‖consInrCLM m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun b => by
    rw [one_mul, consInrCLM_apply]
    exact (norm_cons_le_iff (norm_nonneg b)).2 ⟨by simp, le_rfl⟩

/-- The derivative of `z ↦ (z, b)`. -/
theorem hasFDerivAt_cons_left (z : ℂ) (b : Fin m → ℂ) :
    HasFDerivAt (fun w : ℂ => (Fin.cons w b : Fin (m + 1) → ℂ)) (consInlCLM m) z :=
  (consCLM m).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z b)

/-- The derivative of `b ↦ (z, b)`. -/
theorem hasFDerivAt_cons_right (z : ℂ) (b : Fin m → ℂ) :
    HasFDerivAt (fun w : Fin m → ℂ => (Fin.cons z w : Fin (m + 1) → ℂ)) (consInrCLM m) b :=
  (consCLM m).hasFDerivAt.comp b (hasFDerivAt_prodMk_right z b)

/-! ### Derivatives at real points -/

section RealPoints

variable {f : (Fin m → ℂ) → ℂ} {x : Fin m → ℝ} {n : WithTop ℕ∞} {k : ℕ}

/-- The derivatives of `L ∘ f` along the real points, for a real linear form `L` on `ℂ`, are the
values of `L` at the complex derivatives of `f`. -/
theorem iteratedFDeriv_comp_ofRealVec (L : ℂ →L[ℝ] ℝ) (hf : ContDiffAt ℂ n f (ofRealVec x))
    (hk : k ≤ n) (v : Fin k → Fin m → ℝ) :
    iteratedFDeriv ℝ k (fun u => L (f (ofRealVec u))) x v =
      L (iteratedFDeriv ℂ k f (ofRealVec x) fun i => ofRealVec (v i)) := by
  have hfk : ContDiffAt ℂ k f (ofRealVec x) := hf.of_le hk
  have hfR : ContDiffAt ℝ k f (ofRealVecCLM m x) := hfk.restrict_scalars ℝ
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 (hfR.eventually (by simp))
  have hUo' : IsOpen (ofRealVecCLM m ⁻¹' U) := hUo.preimage (ofRealVecCLM m).continuous
  have hright := (ofRealVecCLM m).iteratedFDerivWithin_comp_right
    (fun z hz => (hU z hz).contDiffWithinAt) hUo.uniqueDiffOn hUo'.uniqueDiffOn hxU le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hUo' hxU, iteratedFDerivWithin_of_isOpen k hUo hxU] at hright
  have hleft := L.iteratedFDeriv_comp_left
    (hfR.comp x (ofRealVecCLM m).contDiff.contDiffAt) (i := k) le_rfl
  have hscal := hfk.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  change iteratedFDeriv ℝ k (L ∘ f ∘ ofRealVecCLM m) x v = _
  rw [hleft, hright, ofRealVecCLM_apply, ← hscal]
  rfl

/-- The real part of a holomorphic function at the real points: its derivatives are the real parts
of the complex derivatives. -/
theorem iteratedFDeriv_re_ofRealVec (hf : ContDiffAt ℂ n f (ofRealVec x)) (hk : k ≤ n)
    (v : Fin k → Fin m → ℝ) :
    iteratedFDeriv ℝ k (fun u => (f (ofRealVec u)).re) x v =
      (iteratedFDeriv ℂ k f (ofRealVec x) fun i => ofRealVec (v i)).re :=
  iteratedFDeriv_comp_ofRealVec Complex.reCLM hf hk v

/-- The derivative of the real part of a holomorphic function at a real point. -/
theorem fderiv_re_ofRealVec (hf : DifferentiableAt ℂ f (ofRealVec x)) (h : Fin m → ℝ) :
    fderiv ℝ (fun u => (f (ofRealVec u)).re) x h = (fderiv ℂ f (ofRealVec x) (ofRealVec h)).re := by
  have hd : HasFDerivAt (fun u => (f (ofRealVec u)).re)
      (Complex.reCLM.comp (((fderiv ℂ f (ofRealVec x)).restrictScalars ℝ).comp (ofRealVecCLM m)))
      x := Complex.reCLM.hasFDerivAt.comp x
        ((hf.hasFDerivAt.restrictScalars ℝ).comp x (ofRealVecCLM m).hasFDerivAt)
  rw [hd.fderiv]
  rfl

/-- The derivatives of the real part along the real points are not larger than the complex
derivatives. -/
theorem norm_iteratedFDeriv_re_ofRealVec_le (hf : ContDiffAt ℂ n f (ofRealVec x)) (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k (fun u => (f (ofRealVec u)).re) x‖ ≤
      ‖iteratedFDeriv ℂ k f (ofRealVec x)‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  rw [iteratedFDeriv_re_ofRealVec hf hk v, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_)
  simp only [norm_ofRealVec]

/-- The derivatives in real directions of a holomorphic function that is real at the real points
near `x` are real at `x`. -/
theorem im_iteratedFDeriv_ofRealVec_eq_zero (hf : ContDiffAt ℂ n f (ofRealVec x)) (hk : k ≤ n)
    (hreal : ∀ᶠ u in nhds x, (f (ofRealVec u)).im = 0) (v : Fin k → Fin m → ℝ) :
    (iteratedFDeriv ℂ k f (ofRealVec x) fun i => ofRealVec (v i)).im = 0 := by
  have h := iteratedFDeriv_comp_ofRealVec Complex.imCLM hf hk v
  have h0 : iteratedFDeriv ℝ k (fun u => Complex.imCLM (f (ofRealVec u))) x =
      iteratedFDeriv ℝ k (fun _ => (0 : ℝ)) x :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ (f₂ := fun _ => (0 : ℝ)) hreal k).eq_of_nhds
  rw [h0, iteratedFDeriv_fun_zero] at h
  exact h.symm

/-- The derivative in a real direction of a holomorphic function that is real at the real points
near `x` is real at `x`. -/
theorem im_fderiv_ofRealVec_eq_zero (hf : ContDiffAt ℂ 1 f (ofRealVec x))
    (hreal : ∀ᶠ u in nhds x, (f (ofRealVec u)).im = 0) (v : Fin m → ℝ) :
    (fderiv ℂ f (ofRealVec x) (ofRealVec v)).im = 0 := by
  simpa only [iteratedFDeriv_one_apply] using
    im_iteratedFDeriv_ofRealVec_eq_zero (k := 1) hf (by simp) hreal fun _ => v

end RealPoints

/-! ### Taylor bounds -/

section Taylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {M : ℝ} {n : ℕ}

/-- **Taylor's formula on a segment**: a bound `M` for the derivative of order `n + 1` on the
segment from `x` to `x + y` bounds the remainder of order `n` by `M ‖y‖ ^ (n + 1)`. -/
theorem norm_sub_taylor_le [CompleteSpace F] {x y : E}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℂ (n + 1) f (x + t • y))
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℂ (n + 1) f (x + t • y)‖ ≤ M) :
    ‖f (x + y) - ∑ k ∈ range (n + 1),
        (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℂ k f x fun _ => y‖ ≤ M * ‖y‖ ^ (n + 1) := by
  have hreal : ∀ k ≤ n + 1, ∀ t ∈ Icc (0 : ℝ) 1, iteratedFDeriv ℝ k f (x + t • y) =
      (iteratedFDeriv ℂ k f (x + t • y)).restrictScalars ℝ := fun k hk t ht =>
    (((hf t ht).of_le (by exact_mod_cast hk)).restrictScalars_iteratedFDeriv (𝕜 := ℝ)).symm
  have hM0 : 0 ≤ M * ‖y‖ ^ (n + 1) :=
    mul_nonneg ((norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)) (by positivity)
  have h := norm_sub_sum_iteratedFDeriv_le (n := n) (M := M)
    (fun t ht => (hf t ht).restrict_scalars ℝ) fun t ht => by
      rw [hreal (n + 1) le_rfl t ht, ContinuousMultilinearMap.norm_restrictScalars]
      exact hM t ht
  have hsum : ∑ k ∈ range (n + 1), (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℂ k f x (fun _ => y) =
      ∑ k ∈ range (n + 1), (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f x fun _ => y :=
    sum_congr rfl fun k hk => by
      have h0 := hreal k (mem_range.1 hk).le 0 ⟨le_rfl, zero_le_one⟩
      rw [zero_smul, add_zero] at h0
      rw [h0]
      rfl
  rw [hsum]
  exact h.trans (div_le_self hM0 (by exact_mod_cast (n + 1).factorial_pos))

end Taylor

end Percolation.Expansion
