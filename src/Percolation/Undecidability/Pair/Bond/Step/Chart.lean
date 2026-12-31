/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Template

/-!
# The chart on pair readings

The chart compares the observed paths with weak squares and the centres with fresh stars.
Its last comparison uses the value of the input polynomial at the estimated marginal.
See `GUIDE.md` §10, arity reduction for bond pair probabilities.
-/

@[expose] public section

open PosetLaws BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

/-- A normalization for the value and first differences on the cube of radius two. -/
def normScale {V : Type*} (D : ℕ) (P : PolyList V) : ℕ :=
  2 + P.coeffSum * (1 + D) * 2 ^ D

/-- The normalization is strictly positive. -/
theorem normScale_pos {V : Type*} (D : ℕ) (P : PolyList V) : 0 < normScale D P := by
  unfold normScale; omega

/-- Normalization needs only the coefficient sum at fixed degree. -/
theorem primrec_normScale {V : Type*} [Primcodable V] (D : ℕ) :
    Primrec (normScale (V := V) D) := by
  unfold normScale
  have h : Primrec fun P : PolyList V => P.coeffSum := PolyList.primrec_coeffSum Primrec.id
  primrec

/-- The normalization strictly dominates values on the unit cube. -/
theorem abs_eval_lt_normScale {V : Type*} (D : ℕ) (P : PolyList V) {x : V → ℝ}
    (h : ∀ v, |x v| ≤ 1) : |P.eval x| < normScale D P := by
  refine (P.abs_eval_le_coeffSum h).trans_lt (Nat.cast_lt.mpr ?_)
  have h₁ : P.coeffSum ≤ P.coeffSum * (1 + D) := Nat.le_mul_of_pos_right _ (by omega)
  have h₂ := h₁.trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) D))
  exact h₂.trans_lt (Nat.lt_add_of_pos_left (by decide))

/-- The normalization bounds the Lipschitz constant on the cube of radius two. -/
theorem abs_eval_sub_le_normScale {V : Type*} {D : ℕ} {P : PolyList V} (hd : P.degree ≤ D)
    {x y : V → ℝ} (hx : ∀ i, |x i| ≤ 2) (hy : ∀ i, |y i| ≤ 2)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : ∀ i, |x i - y i| ≤ δ) :
    |P.eval x - P.eval y| ≤ normScale D P * δ := by
  have hu : P.UsesOnly Set.univ := fun _ _ _ _ => trivial
  refine (hu.abs_eval_sub_le (T := 2) hd (by norm_num) hδ (fun i _ => hx i)
    (fun i _ => hy i) (fun i _ => he i)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hδ
  unfold normScale
  push_cast
  refine le_trans ?_ (le_add_of_nonneg_left (by norm_num))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (Nat.cast_nonneg _)) (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    (by positivity) (by positivity)

/-- Sum of squared residuals after eliminating the fourth side of the reference square. -/
noncomputable def squareError (r : ℝ) (p : Fin 4 → Fin 4 → ℝ) : ℝ :=
  let R := r ^ 3
  let adj := r * (1 - R) + (1 - r) * r ^ 2 * (p 0 3 - R)
  let diag := r ^ 2 * (1 - R) + r * (1 - r ^ 2) * (p 0 3 - R)
  ((1 - R) * p 0 1 - adj) ^ 2 + ((1 - R) * p 1 2 - adj) ^ 2 +
    ((1 - R) * p 2 3 - adj) ^ 2 + ((1 - R) * p 0 2 - diag) ^ 2 +
      ((1 - R) * p 1 3 - diag) ^ 2

/-- Nonnegative error at every reading. -/
theorem squareError_nonneg (r : ℝ) (p : Fin 4 → Fin 4 → ℝ) : 0 ≤ squareError r p := by
  unfold squareError; dsimp only; positivity

namespace StepGeom

variable (G : StepGeom)

/-- Kept labels other than the two endpoints. -/
def others (a : G.PPath) : Finset G.KStruct :=
  univ.filter fun k => k ≠ G.endB a ∧ k ≠ G.endW a

/-- The side comparisons omit exactly the two endpoints. -/
@[simp] theorem mem_others {a : G.PPath} {k : G.KStruct} :
    k ∈ G.others a ↔ k ≠ G.endB a ∧ k ≠ G.endW a := by simp [others]

/-- Three ratios testing unwanted contacts between a path and a kept label. -/
noncomputable def sideRatio (μ : G.PreLaw) (a : G.PPath) (k : G.KStruct) : ℝ :=
  let q := G.quad a
  let b := q 0; let u := q 1; let v := q 2; let w := q 3; let j := G.kStructEmb k
  (6 * (connProb μ j u + connProb μ j v) / (connProb μ j b + connProb μ j w)) ^ 2 +
    (twoAnchorY μ b j u * twoAnchorY μ b w u /
      ((1 - connProb μ b u ^ 2) * twoAnchorY μ b j w)) ^ 2 +
    (twoAnchorY μ w j v * twoAnchorY μ w b v /
      ((1 - connProb μ w v ^ 2) * twoAnchorY μ w j b)) ^ 2

/-- Every term in the side test is nonnegative. -/
theorem sideRatio_nonneg (μ : G.PreLaw) (a : G.PPath) (k : G.KStruct) : 0 ≤ G.sideRatio μ a k := by
  unfold sideRatio; dsimp only; positivity

/-- Sum of the side comparisons. -/
noncomputable def sideSum (μ : G.PreLaw) : ℝ :=
  ∑ a, ∑ k ∈ G.others a, G.sideRatio μ a k

/-- Endpoint penalty for the weak squares. -/
noncomputable def endSum (μ : G.PreLaw) : ℝ :=
  ∑ a, (32 * connProb μ (G.quad a 0) (G.quad a 3)) ^ 2

/-- The labels consulted by one centre. -/
noncomputable def armPre (w : G.Center) : G.Arm w ↪ Fin G.n₀ := (G.armEmb w).trans G.oldEmb

end StepGeom

namespace StepTemplate

variable {G : StepGeom} (T : StepTemplate G)

/-- The total polynomial error in the path readings. -/
noncomputable def pathError (μ : G.PreLaw) : ℝ :=
  ∑ a, squareError (T.bias (G.tau μ) a) (fun i j => connProb μ (G.quad a i) (G.quad a j))

/-- The total path error is nonnegative. -/
theorem pathError_nonneg (μ : G.PreLaw) : 0 ≤ T.pathError μ :=
  sum_nonneg fun _ _ => squareError_nonneg _ _

/-- Signed calibration error of one centre. -/
noncomputable def calibration (μ : G.PreLaw) (w : G.Center) : ℝ :=
  (∑ i, connProb μ (G.center w) (G.armPre w i)) -
    starPsi univ (T.rate w (G.tau μ)) (lawComap (G.armPre w) μ)

/-- Penalty for nominal rates relative to the product of old pair readings. -/
noncomputable def rateSum (μ : G.PreLaw) : ℝ :=
  (∑ w, (4 * ∑ i, T.rate w (G.tau μ) i) ^ 2) / G.p0Val μ ^ 2

/-- A small error scale that absorbs losses from inversion and rare old contacts. -/
noncomputable def tolerance (ε : ℚ) (μ : G.PreLaw) : ℝ :=
  let d := T.det (G.tau μ)
  (ε : ℝ) * G.valLeaf μ * G.p0Val μ * G.tau μ ^ 3 * (d ^ 2 / (1 + d ^ 2))

/-- All tests independent of the input polynomial. -/
noncomputable def fixedSum (ε : ℚ) (μ : G.PreLaw) : ℝ :=
  G.sideSum μ + G.endSum μ + T.rateSum μ +
    (T.pathError μ + ∑ w, T.calibration μ w ^ 2) / T.tolerance ε μ ^ 2

/-- Strict domain conditions for the chart. -/
structure ChartDomain (μ : G.PreLaw) : Prop where
  /-- Positive value leaf. -/
  val_pos : 0 < G.valLeaf μ
  /-- Positive path scale. -/
  tau_pos : 0 < G.tau μ
  /-- All old pairs in the distinguished marginal have positive probability. -/
  prod_pos : 0 < G.p0Val μ
  /-- Nonsingular reading system. -/
  det_ne : T.det (G.tau μ) ≠ 0
  /-- No forced identifications. -/
  distinct : ∀ x y, x ≠ y → connProb μ (G.structEmb x) (G.structEmb y) < 1
  /-- Strict positivity of all three side denominators. -/
  side : ∀ a, ∀ k ∈ G.others a,
    let q := G.quad a; let j := G.kStructEmb k
    0 < connProb μ j (q 0) + connProb μ j (q 3) ∧
    0 < twoAnchorY μ (q 0) j (q 3) ∧ 0 < twoAnchorY μ (q 3) j (q 0)

/-- A positive chart consists of its domain and one strict comparison. -/
structure PassesChart (ε : ℚ) (D : ℕ) (P : PolyList (MargVar G.msIn)) (μ : G.PreLaw) : Prop
    extends T.ChartDomain μ where
  /-- Total cost of all comparisons. -/
  budget : T.fixedSum ε μ +
    4 * (G.valLeaf μ - P.eval (T.evalMargHat μ) / (normScale D P : ℝ)) ^ 2 / G.valLeaf μ ^ 2 < 1

/-- On the domain the error scale is positive. -/
theorem ChartDomain.tolerance_pos {T : StepTemplate G} {μ : G.PreLaw} (h : T.ChartDomain μ)
    {ε : ℚ} (hε : 0 < ε) : 0 < T.tolerance ε μ := by
  have hv := h.val_pos
  have ht := h.tau_pos
  have hp := h.prod_pos
  have hd := h.det_ne
  unfold tolerance; dsimp only; positivity

end StepTemplate

end Percolation.BondPair

/-! ### Rationality of the fixed chart readings -/

open PosetLaws Finset Matrix
open scoped Percolation.Partitions

namespace Percolation.BondPair

variable {X V : Type*}

namespace readingFractions

variable {x : X → V → ℝ} {s : Set X}

private theorem comp {A : Subalgebra ℚ (X → ℝ)} {p : (V → ℝ) → ℝ}
    (hp : p ∈ ratPolyFun Set.univ) (hx : ∀ i, (fun a => x a i) ∈ A) :
    (fun a => p (x a)) ∈ A := by
  induction hp using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨i, -, rfl⟩ := h; exact hx i
  | algebraMap q => exact A.algebraMap_mem q
  | add _ _ _ _ hf hg => exact A.add_mem hf hg
  | mul _ _ _ _ hf hg => exact A.mul_mem hf hg

variable {I : Type*} [Fintype I] [DecidableEq I] {M : X → Matrix I I ℝ}

private theorem det_mem {A : Subalgebra ℚ (X → ℝ)} (h : ∀ i j, (fun a => M a i j) ∈ A) :
    (fun a => (M a).det) ∈ A := by
  let U : Matrix I I ((I × I → ℝ) → ℝ) := of fun i j z => z (i, j)
  exact comp (x := fun a ij => M a ij.1 ij.2) (det_mem_ratPolyFun (M := U)
    (fun i j => coord_mem_ratPolyFun (Set.mem_univ (i, j)))) fun ij => h _ _

private theorem adjugate_mem {A : Subalgebra ℚ (X → ℝ)}
    (h : ∀ i j, (fun a => M a i j) ∈ A) (i j : I) :
    (fun a => (M a).adjugate i j) ∈ A := by
  let U : Matrix I I ((I × I → ℝ) → ℝ) := of fun k l z => z (k, l)
  let z (a : X) (kl : I × I) := M a kl.1 kl.2
  have he (a : X) : U.adjugate i j (z a) = (M a).adjugate i j :=
    congrArg (fun N => N i j) ((Pi.evalRingHom (fun _ => ℝ) (z a)).map_adjugate U)
  simp only [← he]
  exact comp (x := z) (adjugate_mem_ratPolyFun (M := U)
    (fun k l => coord_mem_ratPolyFun (Set.mem_univ (k, l))) i j) fun kl => h _ _

private theorem solve {b : X → I → ℝ} (h : ∀ i j, (fun a => M a i j) ∈ readingFractions x s)
    (hb : ∀ i, (fun a => b a i) ∈ readingFractions x s) (hd : ∀ a ∈ s, (M a).det ≠ 0) (i : I) :
    (fun a => ((M a)⁻¹ *ᵥ b a) i) ∈ readingFractions x s := by
  simp only [Matrix.mulVec, dotProduct, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
    smul_eq_mul]
  simp only [← one_div]
  exact sum_mem fun j _ => mul_mem (mul_mem (div (one_mem _) (det_mem h) hd)
    (adjugate_mem h i j)) (hb j)

private theorem trace_mem {I J : Type*} [Finite I] {A : Subalgebra ℚ (X → ℝ)}
    {p : X → Setoid I → ℝ} (hp : ∀ i, (fun a => p a i) ∈ A) (e : J → I) (j : Setoid J) :
    (fun a => lawComap e (p a) j) ∈ A := by
  simp only [lawComap_apply]
  refine sum_mem fun i _ => ?_
  split_ifs
  · exact hp i
  · exact A.zero_mem

private theorem star_mem {I : Type*} [Fintype I] [DecidableEq I]
    {A : Subalgebra ℚ (X → ℝ)} {t : X → I → ℝ} (ht : ∀ i, (fun a => t a i) ∈ A)
    (i j : Setoid I) : (fun a => starMat (t a) i j) ∈ A := by
  simp only [starMat_apply, starLaw_apply]
  refine sum_mem fun σ _ => ?_
  split_ifs
  · refine sum_mem fun S _ => ?_
    split_ifs
    · exact A.mul_mem (prod_mem fun k _ => ht k) (prod_mem fun k _ => A.sub_mem A.one_mem (ht k))
    · exact A.zero_mem
  · exact A.zero_mem

private theorem calibration_mem {J : Type*} [Fintype J] [DecidableEq J]
    {t : X → J → ℝ} {p : X → Setoid J → ℝ} (ht : ∀ i, (fun a => t a i) ∈ readingFractions x s)
    (hp : ∀ i, (fun a => p a i) ∈ readingFractions x s)
    (hd : ∀ a ∈ s, (starMat (t a)).det ≠ 0) :
    (fun a => starPsi univ (t a) (p a)) ∈ readingFractions x s := by
  simp only [starPsi_def, starMiss_apply]
  refine sum_mem fun i _ => sum_mem fun σ _ => ?_
  exact mul_mem (solve (M := fun a => starMat (t a)) (star_mem ht) hp hd σ)
    (Subalgebra.sub_mem _ (one_mem _) (prod_mem fun j _ => Subalgebra.sub_mem _ (one_mem _) (ht j)))

end readingFractions

private theorem squareError_mem {A : Subalgebra ℚ (X → ℝ)} {r : X → ℝ}
    {p : X → Fin 4 → Fin 4 → ℝ} (hr : r ∈ A) (hp : ∀ i j, (fun a => p a i j) ∈ A) :
    (fun a => squareError (r a) (p a)) ∈ A := by
  have hR := A.pow_mem hr 3
  have h₁ := A.sub_mem A.one_mem hR
  have h₂ := A.sub_mem (hp 0 3) hR
  have h₃ := A.pow_mem hr 2
  have hadj := A.add_mem (A.mul_mem hr h₁)
    (A.mul_mem (A.mul_mem (A.sub_mem A.one_mem hr) h₃) h₂)
  have hdiag := A.add_mem (A.mul_mem h₃ h₁)
    (A.mul_mem (A.mul_mem hr (A.sub_mem A.one_mem h₃)) h₂)
  have h (i j) {f} (hf : f ∈ A) := A.pow_mem (A.sub_mem (A.mul_mem h₁ (hp i j)) hf) 2
  exact A.add_mem (A.add_mem (A.add_mem (A.add_mem (h 0 1 hadj) (h 1 2 hadj))
    (h 2 3 hadj)) (h 0 2 hdiag)) (h 1 3 hdiag)

namespace StepGeom

variable (G : StepGeom) (s : Set G.PreLaw)

/-- A pair probability is one of the available readings. -/
theorem conn_mem (i j : Fin G.n₀) :
    (fun μ => connProb μ i j) ∈ readingFractions (evalMarg G.msPre) s := by
  simpa only [evalMarg_pairVar] using readingFractions.coord (evalMarg G.msPre) s
    (pairVar G.msPre i j)

/-- The product of the distinguished old pair probabilities is polynomial in the readings. -/
theorem p0Val_mem : G.p0Val ∈ readingFractions (evalMarg G.msPre) s := by
  unfold p0Val
  exact readingFractions.prod_mem fun _ _ => G.conn_mem s _ _

private theorem first_mem (π : Setoid (Fin G.m)) :
    (fun μ => lawComap G.first μ π) ∈ readingFractions (evalMarg G.msPre) s :=
  readingFractions.coord (evalMarg G.msPre) s (headVar G.first _ π)

private theorem second_mem (π : Setoid (Fin (G.c + 1))) :
    (fun μ => lawComap G.second μ π) ∈ readingFractions (evalMarg G.msPre) s :=
  readingFractions.coord (evalMarg G.msPre) s (tailVar G.first (headVar G.second _ π))

private theorem armPre_mem (w : G.Center) (π : Setoid (G.Arm w)) :
    (fun μ => lawComap (G.armPre w) μ π) ∈ readingFractions (evalMarg G.msPre) s := by
  cases w with
  | inl i => exact G.first_mem s π
  | inr j =>
    let e : G.T → Fin G.n₀ := G.armPre (.inr j)
    change Setoid G.T at π
    change (fun μ => lawComap e μ π) ∈ _
    have he : e = G.second ∘ G.idxT := by
      funext i
      change _ = G.oldEmb (G.embA (embT G.C (G.idxT.symm (G.idxT i))))
      exact congrArg (fun k => G.oldEmb (G.embA (embT G.C k))) (G.idxT.symm_apply_apply i).symm
    simp only [he, lawComap_comp]
    exact readingFractions.trace_mem (p := lawComap G.second) (G.second_mem s) G.idxT π

private theorem readings_mem (i : G.Row) :
    (fun μ => G.readings μ i) ∈ readingFractions (evalMarg G.msPre) s := by
  rcases i with π | ⟨i, j⟩
  · exact G.first_mem s π
  · exact Subalgebra.sub_mem _ (one_mem _) (G.conn_mem s _ _)

end StepGeom

namespace StepTemplate

variable {G : StepGeom} (T : StepTemplate G)

/-- The path discrepancy is an integer polynomial up to a fixed positive scale, for all laws. -/
theorem exists_pathError_poly : ∃ (k : ℕ) (E : PolyList (MargVar G.msPre)), 0 < k ∧
    ∀ μ : G.PreLaw, E.eval (evalMarg G.msPre μ) = (k : ℝ) * T.pathError μ := by
  let f (x : MargVar G.msPre → ℝ) := ∑ a,
    squareError (T.bias (x (pairVar G.msPre G.r₀ G.leafTau)) a)
      (fun i j => x (pairVar G.msPre (G.quad a i) (G.quad a j)))
  have hf : f ∈ ratPolyFun Set.univ := by
    refine readingFractions.sum_mem fun a _ => squareError_mem ?_ (fun _ _ =>
      coord_mem_ratPolyFun (Set.mem_univ _))
    exact mul_mem (Subalgebra.algebraMap_mem _ (T.pathD a)) (coord_mem_ratPolyFun (Set.mem_univ _))
  obtain ⟨k, E, hk, -, he⟩ := exists_polyList_eval_eq hf
  refine ⟨k, E, hk, fun μ => ?_⟩
  simp only [he, f, evalMarg_pairVar, pathError, StepGeom.tau]

variable {s : Set G.PreLaw}

private theorem rate_mem (w : G.Center) (i : G.Arm w) :
    (fun μ => T.rate w (G.tau μ) i) ∈ readingFractions (evalMarg G.msPre) s := by
  simp only [rate_apply]
  exact pow_mem (mul_mem (Subalgebra.algebraMap_mem _ (T.pathD ⟨w, i⟩))
    (G.conn_mem s G.r₀ G.leafTau)) _

private theorem tau_mem {μ : G.PreLaw} (h : μ ∈ bondLaws (Fin G.n₀)) :
    G.tau μ ∈ Set.Icc (0 : ℝ) 1 :=
  connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ h) _ _

private theorem matrix_mem (hs : s ⊆ bondLaws (Fin G.n₀)) (i j : Setoid G.A) :
    (fun μ => T.matrix (G.tau μ) i j) ∈ readingFractions (evalMarg G.msPre) s := by
  obtain ⟨d, M, hd, hM, he⟩ := T.exists_matrix_fraction
  let z (μ : G.PreLaw) (_ : Unit) := G.tau μ
  have hz (k : Unit) : (fun μ => z μ k) ∈ readingFractions (evalMarg G.msPre) s :=
    G.conn_mem s _ _
  have hp := readingFractions.comp (x := z) (hM i j) hz
  have hq := readingFractions.comp (x := z) hd hz
  obtain ⟨p, hp, e, he', hv⟩ := readingFractions.div hp hq
    (fun μ hμ => (he _ (tau_mem (G := G) (hs hμ))).1)
  refine ⟨p, hp, e, he', fun μ hμ => ⟨(hv μ hμ).1, ?_⟩⟩
  exact ((he _ (tau_mem (G := G) (hs hμ))).2 i j).trans (hv μ hμ).2

/-- The selected determinant is a rational function without poles on the bond laws. -/
theorem det_mem (hs : s ⊆ bondLaws (Fin G.n₀)) :
    (fun μ => T.det (G.tau μ)) ∈ readingFractions (evalMarg G.msPre) s :=
  readingFractions.det_mem (M := fun μ => T.matrix (G.tau μ)) (T.matrix_mem hs)

/-- On the nonsingular part of the bond laws every estimated reading is rational. -/
theorem evalMargHat_mem (hs : s ⊆ bondLaws (Fin G.n₀)) (hd : ∀ μ ∈ s, T.det (G.tau μ) ≠ 0)
    (i : MargVar G.msIn) :
    (fun μ => T.evalMargHat μ i) ∈ readingFractions (evalMarg G.msPre) s := by
  change Setoid (Fin (G.m + 1)) ⊕ MargVar G.rest at i
  cases i with
  | inl π =>
    refine readingFractions.trace_mem (p := T.estimate) ?_ (finSuccEquiv G.m) π
    exact readingFractions.solve (M := fun μ => T.matrix (G.tau μ))
      (b := fun μ => G.readings μ ∘ T.rowSel) (T.matrix_mem hs)
      (fun i => G.readings_mem s (T.rowSel i)) hd
  | inr v =>
    have h := readingFractions.coord (evalMarg G.msPre) s
      (tailVar G.first (tailVar G.second (liftVar G.oldEmb G.rest v)))
    change (fun μ => evalMarg (G.rest.mapLabels G.oldEmb) μ (liftVar G.oldEmb G.rest v)) ∈ _ at h
    simp only [evalMarg_liftVar] at h
    exact h

private theorem calibration_mem (hs : s ⊆ bondLaws (Fin G.n₀)) (w : G.Center) :
    (fun μ => T.calibration μ w) ∈ readingFractions (evalMarg G.msPre) s := by
  unfold calibration
  refine Subalgebra.sub_mem _ (readingFractions.sum_mem fun _ _ => G.conn_mem s _ _)
    (readingFractions.calibration_mem (t := fun μ => T.rate w (G.tau μ))
      (p := lawComap (G.armPre w)) (T.rate_mem w) (G.armPre_mem s w) ?_)
  intro μ hμ
  have hτ := tau_mem (G := G) (hs hμ)
  exact starMat_det_ne_zero_of_sum_le (T.rate_isBias w hτ) (T.sum_rate_le_quarter w hτ)

private theorem tolerance_mem (hs : s ⊆ bondLaws (Fin G.n₀)) (ε : ℚ) :
    T.tolerance ε ∈ readingFractions (evalMarg G.msPre) s := by
  let A := readingFractions (evalMarg G.msPre) s
  have hd := A.pow_mem (T.det_mem hs) 2
  have hr := readingFractions.div hd (A.add_mem A.one_mem hd) (fun μ _ =>
    (show 0 < 1 + T.det (G.tau μ) ^ 2 by positivity).ne')
  exact A.mul_mem (A.mul_mem (A.mul_mem (A.mul_mem (A.algebraMap_mem ε)
    (G.conn_mem s G.r₀ G.leafV)) (G.p0Val_mem s)) (A.pow_mem (G.conn_mem s G.r₀ G.leafTau) 3)) hr

private theorem sideRatio_mem (hs : s ⊆ bondLaws (Fin G.n₀)) (hc : ∀ μ ∈ s, T.ChartDomain μ)
    (a : G.PPath) (k : G.KStruct) (hk : k ∈ G.others a) :
    (fun μ => G.sideRatio μ a k) ∈ readingFractions (evalMarg G.msPre) s := by
  let A := readingFractions (evalMarg G.msPre) s
  have hp := G.conn_mem s
  have hy (b i j) : (fun μ => twoAnchorY μ b i j) ∈ A :=
    A.sub_mem (hp i j) (A.mul_mem (hp i b) (hp j b))
  have hl (i j : Fin 4) (h : i ≠ j) (μ : G.PreLaw) (hμ : μ ∈ s) :
      0 < 1 - connProb μ (G.quad a i) (G.quad a j) ^ 2 := by
    have h₀ := (connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ (hs hμ))
      (G.quad a i) (G.quad a j)).1
    have h₁ := (hc μ hμ).distinct _ _ ((quadEmb_injective (G.endB_ne_endW a)).ne h)
    exact sub_pos.mpr (pow_lt_one₀ h₀ h₁ (by decide))
  let q := G.quad a
  let j := G.kStructEmb k
  have hd (i l : Fin 4) := A.sub_mem A.one_mem (A.pow_mem (hp (q i) (q l)) 2)
  have h₁ := readingFractions.div
    (A.mul_mem (A.natCast_mem 6) (A.add_mem (hp j (q 1)) (hp j (q 2))))
    (A.add_mem (hp j (q 0)) (hp j (q 3))) (fun μ hμ => ((hc μ hμ).side a k hk).1.ne')
  have h₂ := readingFractions.div (A.mul_mem (hy (q 0) j (q 1)) (hy (q 0) (q 3) (q 1)))
    (A.mul_mem (hd 0 1) (hy (q 0) j (q 3))) (fun μ hμ =>
      (mul_pos (hl 0 1 (by decide) μ hμ) ((hc μ hμ).side a k hk).2.1).ne')
  have h₃ := readingFractions.div (A.mul_mem (hy (q 3) j (q 2)) (hy (q 3) (q 0) (q 2)))
    (A.mul_mem (hd 3 2) (hy (q 3) j (q 0))) (fun μ hμ =>
      (mul_pos (hl 3 2 (by decide) μ hμ) ((hc μ hμ).side a k hk).2.2).ne')
  exact A.add_mem (A.add_mem (A.pow_mem h₁ 2) (A.pow_mem h₂ 2)) (A.pow_mem h₃ 2)

/-- All fixed penalties are rational on the chart domain, including calibration by inversion. -/
theorem fixedSum_mem (hs : s ⊆ bondLaws (Fin G.n₀)) (hc : ∀ μ ∈ s, T.ChartDomain μ)
    {ε : ℚ} (hε : 0 < ε) : T.fixedSum ε ∈ readingFractions (evalMarg G.msPre) s := by
  let A := readingFractions (evalMarg G.msPre) s
  have hside : G.sideSum ∈ A := readingFractions.sum_mem fun a _ =>
    readingFractions.sum_mem fun k hk => T.sideRatio_mem hs hc a k hk
  have hend : G.endSum ∈ A := readingFractions.sum_mem fun a _ =>
    A.pow_mem (A.mul_mem (A.natCast_mem 32) (G.conn_mem s (G.quad a 0) (G.quad a 3))) 2
  have hrate : T.rateSum ∈ A := readingFractions.div (readingFractions.sum_mem fun w _ =>
    A.pow_mem (A.mul_mem (A.natCast_mem 4) (readingFractions.sum_mem fun i _ => T.rate_mem w i)) 2)
    (A.pow_mem (G.p0Val_mem s) 2) (fun μ hμ => pow_ne_zero _ (hc μ hμ).prod_pos.ne')
  have hpath : T.pathError ∈ A := by
    unfold pathError
    exact readingFractions.sum_mem fun a _ => squareError_mem
      (A.mul_mem (A.algebraMap_mem (T.pathD a)) (G.conn_mem s G.r₀ G.leafTau))
      (fun _ _ => G.conn_mem s _ _)
  exact A.add_mem (A.add_mem (A.add_mem hside hend) hrate) (readingFractions.div
    (A.add_mem hpath (readingFractions.sum_mem fun w _ => A.pow_mem (T.calibration_mem hs w) 2))
    (A.pow_mem (T.tolerance_mem hs ε) 2) (fun μ hμ =>
      pow_ne_zero _ ((hc μ hμ).tolerance_pos hε).ne'))

end StepTemplate

end Percolation.BondPair
