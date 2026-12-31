/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Instances.Matrix
public import Percolation.Undecidability.Pair.Bond.Step.Layout
public import Percolation.Undecidability.Pair.Bond.Stars.Calibration

/-!
# A rational choice of path parameters and a square system of readings

The matrix is kept as a real function of one common scale. At scale one the selected
minor is invertible. The chart uses its determinant and the resulting estimate of the
missing marginal. See `GUIDE.md` §10, bond pair probabilities.
-/

@[expose] public section

open PosetLaws BernoulliCube Matrix Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

namespace StepGeom

variable (G : StepGeom)

/-- Labels in the missing marginal. -/
abbrev A := Option (Fin G.m)

/-- A row is a marginal atom or a pair of centres. -/
abbrev Row := Setoid (Fin G.m) ⊕ (Fin G.h × Fin G.l)

/-- A law on the labels before attaching the monitors. -/
abbrev PreLaw := Setoid (Fin G.n₀) → ℝ

/-- The scale read from the first leaf. -/
noncomputable def tau (μ : G.PreLaw) := connProb μ G.r₀ G.leafTau

/-- The normalized test value read from the other leaf. -/
noncomputable def valLeaf (μ : G.PreLaw) := connProb μ G.r₀ G.leafV

/-- All original pair readings in the distinguished marginal, multiplied together. -/
noncomputable def p0Val (μ : G.PreLaw) : ℝ :=
  ∏ p ∈ univ.filter (fun p : Fin (G.m + 1) × Fin (G.m + 1) => p.1 < p.2),
    connProb μ (G.oldEmb (G.fA p.1)) (G.oldEmb (G.fA p.2))

/-- Embedding of the omitted marginal into the enlarged alphabet. -/
noncomputable def embPre : G.A ↪ Fin G.n₀ := G.embA.trans G.oldEmb

/-- The full marginal to be recovered. -/
noncomputable def marginal (μ : G.PreLaw) := lawComap G.embPre μ

/-- Read the right-hand side of the system. -/
noncomputable def readings (μ : G.PreLaw) : G.Row → ℝ :=
  Sum.elim (lawComap G.first μ) fun p => 1 - connProb μ (G.center (.inl p.1)) (G.center (.inr p.2))

/-- A marginal row. -/
@[simp] theorem readings_inl (μ : G.PreLaw) (π : Setoid (Fin G.m)) :
    G.readings μ (.inl π) = lawComap G.first μ π := rfl

/-- A pair row is a separation probability. -/
@[simp] theorem readings_inr (μ : G.PreLaw) (i : Fin G.h) (j : Fin G.l) :
    G.readings μ (.inr (i, j)) = 1 - connProb μ (G.center (.inl i)) (G.center (.inr j)) := rfl

end StepGeom

/-- Nominal bond biases, together with a full-rank selection of rows. -/
structure StepTemplate (G : StepGeom) where
  /-- Rational bias of each of the three bonds in an arm at unit scale. -/
  pathD : G.PPath → ℚ
  /-- All three bonds have a positive, small bias. -/
  bounds : ∀ a, 0 < pathD a ∧ (pathD a : ℝ) < 1 / (100 * ((G.m + 1 : ℕ) : ℝ) ^ 2)
  /-- Rows of the invertible minor. -/
  rowSel : Setoid G.A → G.Row
  /-- The minor is nonsingular at unit scale. -/
  hdet_one : ((rectMatrix G.C (fun i b => (pathD ⟨.inl i, b⟩ : ℝ) ^ 3)
    (fun j x => (pathD ⟨.inr j, x⟩ : ℝ) ^ 3)).submatrix rowSel id).det ≠ 0

/-- Choose a single template, independently of the input polynomial. -/
theorem exists_stepTemplate (G : StepGeom) : Nonempty (StepTemplate G) := by
  let : Nonempty (Fin G.m) := ⟨⟨0, G.hcm.bot_lt⟩⟩
  let δ : ℝ := 1 / (100 * ((G.m + 1 : ℕ) : ℝ) ^ 2)
  have hδ : δ < 1 := by
    have h : (1 : ℝ) ≤ (G.m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
    exact (div_lt_one (by positivity)).mpr
      (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 100) (le_mul_of_one_le_right (by norm_num)
        (one_le_pow₀ h)))
  obtain ⟨d, e, sel, hd, he, hs⟩ := exists_rectangular_ratCube_minor G.C G.card_C_pos
    (show 0 < δ by unfold δ; positivity) hδ
  have hh : rectH (Fintype.card (Fin G.m)) G.C.card = G.h := by rw [Fintype.card_fin, G.card_C]
  have hl : rectL G.C.card = G.l := by rw [G.card_C]
  let p : ∀ w : G.Center, G.Arm w → ℚ := Sum.rec
    (fun i => d (i.cast hh.symm)) (fun j => e (j.cast hl.symm))
  let rows : Setoid G.A → G.Row := fun r =>
    (sel r).map id (fun ij => (ij.1.cast hh, ij.2.cast hl))
  refine ⟨⟨fun a => p a.1 a.2, ?_, rows, ?_⟩⟩
  · rintro ⟨i | j, a⟩
    · exact hd _ a
    · exact he _ a
  · refine ne_of_eq_of_ne (congrArg Matrix.det ?_) hs
    ext r π
    simp only [Matrix.submatrix_apply, rows, id_eq]
    cases sel r with
    | inl σ => simp only [Sum.map_inl, id_eq, rectMatrix_inl]
    | inr ij => simp only [Sum.map_inr, rectMatrix_inr, p, Fin.cast_cast, Fin.cast_refl, id_eq]

namespace StepTemplate

variable {G : StepGeom} (T : StepTemplate G)

/-- Positive bias at scale one. -/
theorem pathD_pos (a : G.PPath) : 0 < (T.pathD a : ℝ) := Rat.cast_pos.mpr (T.bounds a).1

/-- A uniform bound on the bond bias. -/
theorem pathD_le_inv100 (a : G.PPath) : (T.pathD a : ℝ) ≤ 1 / 100 := by
  have h : (1 : ℝ) ≤ (G.m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos _
  exact (T.bounds a).2.le.trans (one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h)))

/-- A path has three equal nominal biases. -/
noncomputable def bias (τ : ℝ) (a : G.PPath) : ℝ := (T.pathD a : ℝ) * τ

/-- Effective arm rates at a centre. -/
noncomputable def rate (w : G.Center) (τ : ℝ) (i : G.Arm w) := T.bias τ ⟨w, i⟩ ^ 3

/-- Pointwise expression for an effective rate. -/
theorem rate_apply (w : G.Center) (τ : ℝ) (i : G.Arm w) :
    T.rate w τ i = ((T.pathD ⟨w, i⟩ : ℝ) * τ) ^ 3 := rfl

/-- The path bias is small throughout the unit interval. -/
theorem bias_mem_Icc {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (a : G.PPath) :
    T.bias τ a ∈ Set.Icc (0 : ℝ) (1 / 100) :=
  ⟨mul_nonneg (T.pathD_pos _).le hτ.1,
    (mul_le_of_le_one_right (T.pathD_pos _).le hτ.2).trans (T.pathD_le_inv100 _)⟩

/-- The nominal rates are valid Bernoulli biases. -/
theorem rate_isBias (w : G.Center) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : IsBias (T.rate w τ) := by
  intro i
  obtain ⟨h, h'⟩ := T.bias_mem_Icc hτ ⟨w, i⟩
  exact ⟨pow_nonneg h _, pow_le_one₀ h (h'.trans (by norm_num))⟩

/-- A uniform cube bound on the total rate. -/
theorem sum_rate_le (w : G.Center) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ i, T.rate w τ i ≤ (G.m : ℝ) * τ ^ 3 := by
  have hi (i : G.Arm w) : T.rate w τ i ≤ τ ^ 3 := by
    have h := T.pathD_pos ⟨w, i⟩
    rw [rate_apply]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left hτ ((T.pathD_le_inv100 _).trans (by norm_num))) _
  refine (sum_le_sum fun i _ => hi i).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.card_arm_le w)) (by positivity)

/-- Each centre is in the calibration regime, including at unit scale. -/
theorem sum_rate_le_quarter (w : G.Center) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, T.rate w τ i ≤ 1 / 4 := by
  let M : ℝ := (G.m + 1 : ℕ)
  have hm : 1 ≤ M := Nat.one_le_cast.mpr (Nat.succ_pos G.m)
  have hm' : (Fintype.card (G.Arm w) : ℝ) ≤ M :=
    Nat.cast_le.mpr ((G.card_arm_le w).trans (Nat.le_succ _))
  have hi (i : G.Arm w) : T.rate w τ i ≤ 1 / (100 * M ^ 2) := by
    obtain ⟨h, h'⟩ := T.bias_mem_Icc hτ ⟨w, i⟩
    refine (pow_le_of_le_one h (h'.trans (by norm_num)) (by norm_num : (3 : ℕ) ≠ 0)).trans ?_
    exact (mul_le_of_le_one_right (T.pathD_pos _).le hτ.2).trans (T.bounds _).2.le
  refine (sum_le_sum fun i _ => hi i).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [hm, hm', sq_nonneg (M - 1)]

/-- The rectangular system restricted to the chosen rows. -/
noncomputable def matrix (τ : ℝ) : Matrix (Setoid G.A) (Setoid G.A) ℝ :=
  (rectMatrix G.C (fun i => T.rate (.inl i) τ)
    (fun j => T.rate (.inr j) τ)).submatrix T.rowSel id

/-- The selected determinant. -/
noncomputable def det (τ : ℝ) := (T.matrix τ).det

/-- Invertibility at unit scale. -/
theorem det_one_ne_zero : T.det 1 ≠ 0 := by
  have h (w : G.Center) : T.rate w 1 = fun i => (T.pathD ⟨w, i⟩ : ℝ) ^ 3 := by
    funext i
    rw [rate_apply, mul_one]
  simp only [det, matrix, h]
  exact T.hdet_one

/-- Estimate of the missing marginal by the square linear system. -/
noncomputable def estimate (μ : G.PreLaw) : Setoid G.A → ℝ :=
  (T.matrix (G.tau μ))⁻¹ *ᵥ (G.readings μ ∘ T.rowSel)

/-- The estimated input vector retains all readings outside the first marginal. -/
noncomputable def evalMargHat (μ : G.PreLaw) : MargVar G.msIn → ℝ :=
  Sum.elim (lawComap (finSuccEquiv G.m) (T.estimate μ))
    (evalMarg G.rest (lawComap G.oldEmb μ))

/-- Exact recovery of the first marginal suffices for all input variables. -/
theorem evalMargHat_eq {μ : G.PreLaw} (h : T.estimate μ = G.marginal μ) :
    T.evalMargHat μ = evalMarg G.msIn (lawComap G.oldEmb μ) := by
  rw [evalMargHat, h, StepGeom.marginal, ← lawComap_comp]
  have he : G.embPre ∘ finSuccEquiv G.m = G.oldEmb ∘ G.fA := by
    funext i
    change G.oldEmb (G.fA ((finSuccEquiv _).symm (finSuccEquiv _ i))) = _
    rw [Equiv.symm_apply_apply]; rfl
  rw [he, lawComap_comp]
  rfl

end StepTemplate

end Percolation.BondPair

/-! ### Rational entries and control of the selected minor -/

open Finset Filter Topology
open scoped Percolation.Partitions

namespace Percolation.BondPair.StepTemplate

/-- Rational functions of the scale with no poles on the unit interval. -/
private noncomputable abbrev scaleFractions : Subalgebra ℚ (ℝ → ℝ) :=
  readingFractions (fun τ (_ : Unit) => τ) (Set.Icc 0 1)

private theorem scale_const (q : ℚ) : (fun _ : ℝ => (q : ℝ)) ∈ scaleFractions := by
  simpa only [Pi.algebraMap_def, eq_ratCast] using scaleFractions.algebraMap_mem q

private theorem scale_id : (fun τ => τ) ∈ scaleFractions :=
  readingFractions.coord (fun τ (_ : Unit) => τ) (Set.Icc 0 1) ()

private theorem scale_inv {f : ℝ → ℝ} (hf : f ∈ scaleFractions)
    (hne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, f τ ≠ 0) : (fun τ => (f τ)⁻¹) ∈ scaleFractions := by
  simpa only [Pi.one_apply, one_div] using readingFractions.div scaleFractions.one_mem hf hne

/-- A rate on the half-open cube, including the zero extension to unused arms. -/
private def RegularRate (r : ℝ → ℝ) : Prop :=
  r ∈ scaleFractions ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1, r τ ∈ Set.Ico (0 : ℝ) 1

private theorem regularRate_zero : RegularRate (fun _ => 0) :=
  ⟨scaleFractions.zero_mem, fun _ _ => ⟨le_rfl, zero_lt_one⟩⟩

section Stars

variable {A : Type*} [Fintype A] [DecidableEq A] {t s : ℝ → A → ℝ}

private theorem scale_pointed (ht : ∀ i, RegularRate (fun τ => t τ i))
    (π : Setoid A) (L : Finset A) : (fun τ => starPointedVal π L (t τ)) ∈ scaleFractions := by
  let N (τ : ℝ) (K : Finset A) := (∏ i ∈ K, (1 - t τ i)⁻¹) - 1
  have hN (K) : (fun τ => N τ K) ∈ scaleFractions := by
    have hprod : (fun τ => ∏ i ∈ K, (1 - t τ i)⁻¹) ∈ scaleFractions := by
      refine readingFractions.prod_mem fun i _ =>
        scale_inv (scaleFractions.sub_mem scaleFractions.one_mem (ht i).1) fun τ hτ => ?_
      exact (sub_pos.mpr ((ht i).2 τ hτ).2).ne'
    exact scaleFractions.sub_mem hprod scaleFractions.one_mem
  have hD : (fun τ => 1 + ∑ K ∈ blockSet π, N τ K) ∈ scaleFractions :=
    scaleFractions.add_mem scaleFractions.one_mem (readingFractions.sum_mem fun i _ => hN i)
  have hne (τ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 1 + ∑ K ∈ blockSet π, N τ K ≠ 0 := by
    unfold N
    rw [one_add_sum_sub_one_eq_eval_starDenom]
    exact (zero_lt_one.trans_le (one_le_eval_starDenom (fun i => ((ht i).2 τ hτ).1)
      (fun i => ((ht i).2 τ hτ).2) π)).ne'
  simp only [starPointedVal_def, div_eq_mul_inv]
  exact scaleFractions.mul_mem (hN L) (scale_inv hD hne)

private theorem scale_pairedCoeff (ht : ∀ i, RegularRate (fun τ => t τ i))
    (hs : ∀ i, RegularRate (fun τ => s τ i)) (π : Setoid A) :
    (fun τ => pairedCoeff π (t τ) (s τ)) ∈ scaleFractions := by
  have hprod (L K : Finset A) := scaleFractions.mul_mem (scale_pointed ht π L)
    (scale_pointed hs π K)
  by_cases h : π = ⊤
  · subst π
    simp only [pairedCoeff_top]
    exact scaleFractions.sub_mem scaleFractions.one_mem (hprod univ univ)
  have hc (k : ℕ) : (fun _ : ℝ => sepCoeff k) ∈ scaleFractions := by
    rw [sepCoeff_eq_colourWeight, ← Rat.cast_intCast]
    exact scale_const _
  simp only [pairedCoeff_of_ne_top h]
  exact scaleFractions.mul_mem (hc _)
    (readingFractions.sum_mem fun L _ => readingFractions.sum_mem fun K _ => hprod L K)

private theorem scale_pairedResponse (ht : ∀ i, RegularRate (fun τ => t τ i))
    (hs : ∀ i, RegularRate (fun τ => s τ i)) (σ : Setoid A) :
    (fun τ => pairedResponse (t τ) (s τ) (Pi.single σ 1)) ∈ scaleFractions := by
  simp only [pairedResponse_apply]
  refine readingFractions.sum_mem fun π _ => ?_
  have h : (fun _ : ℝ => lowerSum π (Pi.single σ 1)) ∈ scaleFractions := by
    rw [lowerSum_apply, lawProb_single]
    by_cases hm : σ ∈ Set.Iic π
    · rw [Set.indicator_of_mem hm, Pi.one_apply]; exact scaleFractions.one_mem
    · rw [Set.indicator_of_notMem hm]; exact scaleFractions.zero_mem
  exact scaleFractions.mul_mem (scale_pairedCoeff ht hs π) h

end Stars

variable {G : StepGeom} (T : StepTemplate G)

private theorem regularRate_rate (w : G.Center) (i : G.Arm w) :
    RegularRate (fun τ => T.rate w τ i) := by
  refine ⟨scaleFractions.pow_mem (scaleFractions.mul_mem (scale_const (T.pathD ⟨w, i⟩))
    scale_id) 3, fun τ hτ => ?_⟩
  obtain ⟨h0, h1⟩ := T.bias_mem_Icc hτ ⟨w, i⟩
  exact ⟨pow_nonneg h0 _, pow_lt_one₀ h0 (h1.trans_lt (by norm_num)) (by norm_num)⟩

private theorem scale_entry (i j : Setoid G.A) : (fun τ => T.matrix τ i j) ∈ scaleFractions := by
  let t : ℝ → Fin G.h → Fin G.m → ℝ := fun τ k => T.rate (.inl k) τ
  let s : ℝ → Fin G.l → G.T → ℝ := fun τ k => T.rate (.inr k) τ
  change (fun τ => rectMatrix G.C (t τ) (s τ) (T.rowSel i) j) ∈ scaleFractions
  cases T.rowSel i with
  | inl σ =>
    simp only [rectMatrix_inl]
    split_ifs
    · exact scaleFractions.one_mem
    · exact scaleFractions.zero_mem
  | inr p =>
    simp only [rectMatrix_inr]
    apply scale_pairedResponse
    · rintro (_ | b)
      · exact regularRate_zero
      · exact T.regularRate_rate (.inl p.1) b
    · rintro (_ | b)
      · exact T.regularRate_rate (.inr p.2) none
      · by_cases hb : b ∈ G.C
        · simp only [extT_some, dite_eq_left hb]
          exact T.regularRate_rate (.inr p.2) (some ⟨b, hb⟩)
        · simp only [extT_of_notMem _ _ hb]
          exact regularRate_zero

/-- The entries of the original reading matrix share a rational polynomial denominator
which never vanishes on the closed unit interval. -/
theorem exists_matrix_fraction :
    ∃ (d : (Unit → ℝ) → ℝ) (M : Matrix (Setoid G.A) (Setoid G.A) ((Unit → ℝ) → ℝ)),
      d ∈ ratPolyFun Set.univ ∧ (∀ i j, M i j ∈ ratPolyFun Set.univ) ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, d (fun _ => τ) ≠ 0 ∧
        ∀ i j, T.matrix τ i j = M i j (fun _ => τ) / d (fun _ => τ) := by
  have he (p : Setoid G.A × Setoid G.A) :
      ∃ n ∈ ratPolyFun (Set.univ : Set Unit), ∃ d ∈ ratPolyFun (Set.univ : Set Unit),
        ∀ τ ∈ Set.Icc (0 : ℝ) 1, d (fun _ => τ) ≠ 0 ∧
          T.matrix τ p.1 p.2 = n (fun _ => τ) / d (fun _ => τ) := T.scale_entry p.1 p.2
  choose n hn d hd h using he
  refine ⟨∏ p, d p, Matrix.of (fun i j => n (i, j) * ∏ p ∈ univ.erase (i, j), d p),
    Subalgebra.prod_mem _ fun p _ => hd p, fun i j => mul_mem (hn (i, j))
      (Subalgebra.prod_mem _ fun p _ => hd p), fun τ hτ => ?_⟩
  simp only [Finset.prod_apply, Matrix.of_apply, Pi.mul_apply]
  have hne (p) := (h p τ hτ).1
  refine ⟨prod_ne_zero_iff.mpr fun p _ => hne p, fun i j => ?_⟩
  rw [← mul_prod_erase _ _ (mem_univ (i, j)),
    mul_div_mul_right _ _ (prod_ne_zero_iff.mpr fun p _ => hne p)]
  exact (h (i, j) τ hτ).2

private theorem exists_univariate {f : (Unit → ℝ) → ℝ} (hf : f ∈ ratPolyFun Set.univ) :
    ∃ p : Polynomial ℝ, ∀ τ, p.eval τ = f (fun _ => τ) := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨i, _, rfl⟩ := hf
    exact ⟨Polynomial.X, fun τ => Polynomial.eval_X⟩
  | algebraMap q =>
    exact ⟨Polynomial.C (q : ℝ), fun τ => by
      rw [Polynomial.eval_C, Pi.algebraMap_apply, eq_ratCast]⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, fun τ => by rw [Polynomial.eval_add, hp, hq, Pi.add_apply]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p * q, fun τ => by rw [Polynomial.eval_mul, hp, hq, Pi.mul_apply]⟩

/-- The reading system is invertible at all sufficiently small positive scales. -/
theorem eventually_det_ne_zero : ∀ᶠ τ in 𝓝[>] (0 : ℝ), T.det τ ≠ 0 := by
  obtain ⟨d, M, -, hM, h⟩ := T.exists_matrix_fraction
  obtain ⟨p, hp⟩ := exists_univariate (det_mem_ratPolyFun hM)
  have he (τ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : p.eval τ ≠ 0 ↔ T.det τ ≠ 0 := by
    have hm : Matrix.of (fun i j => M i j (fun _ => τ)) = d (fun _ => τ) • T.matrix τ := by
      ext i j
      rw [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, (h τ hτ).2, mul_div_cancel₀ _ (h τ hτ).1]
    rw [hp, hm, Matrix.det_smul, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (h τ hτ).1)]
    rfl
  have hn : p ≠ 0 := by
    intro hz
    exact (he 1 ⟨zero_le_one, le_rfl⟩).mpr T.det_one_ne_zero (by rw [hz, Polynomial.eval_zero])
  have hroot := (Polynomial.eventually_cofinite_not_isRoot hn).filter_mono
    ((nhdsGT_le_nhdsNE 0).trans (nhdsNE_le_cofinite 0))
  have hi : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Set.Icc (0 : ℝ) 1 := Icc_mem_nhdsGT zero_lt_one
  exact (hi.and hroot).mono fun τ hτ => (he τ hτ.1).mp hτ.2

/-- All entries of the adjugate of the reading matrix are uniformly bounded, including
at singular scales. -/
theorem exists_adjugate_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i j, |(T.matrix τ).adjugate i j| ≤ B := by
  obtain ⟨d, M, hd, hM, h⟩ := T.exists_matrix_fraction
  obtain ⟨q, hq⟩ := exists_univariate hd
  have hc : Continuous (fun τ : Set.Icc (0 : ℝ) 1 => T.matrix τ) := by
    refine continuous_matrix fun i j => ?_
    obtain ⟨p, hp⟩ := exists_univariate (hM i j)
    have he (τ : Set.Icc (0 : ℝ) 1) : T.matrix τ i j = p.eval τ.val / q.eval τ.val := by
      rw [hp, hq, (h τ τ.property).2]
    simp_rw [he]
    exact (p.continuous.comp continuous_subtypeVal).div (q.continuous.comp continuous_subtypeVal)
      fun τ => (hq τ.val).trans_ne (h τ τ.property).1
  choose C hC using fun i j => isCompact_univ.exists_bound_of_continuousOn
    (hc.matrix_adjugate.matrix_elem i j).continuousOn
  obtain ⟨B, hB⟩ := Finite.exists_le (Function.uncurry C)
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left ..), fun τ hτ i j => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC i j ⟨τ, hτ⟩ (Set.mem_univ _)).trans ((hB (i, j)).trans (le_max_right ..))

end Percolation.BondPair.StepTemplate
