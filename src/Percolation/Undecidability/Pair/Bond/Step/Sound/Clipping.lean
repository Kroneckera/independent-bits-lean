/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.Bond.Step.Sound.Unpack
public import Percolation.Undecidability.Pair.Bond.Square.Stability

/-!
# Clipping the missing square bias

The polynomial residual controls the readings before clipping. Harris' inequality along the
three observed sides controls the negative part of the fourth bias. The weak square bound
then controls the mass of the forbidden event. See `GUIDE.md` §10, bond pairs.
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation.BondPair

/-- Connection probabilities along a two-link chain in a bond law. -/
theorem chain_le {X : Type*} [Finite X] {μ : Setoid X → ℝ} (hμ : μ ∈ bondLaws X)
    (i j k : X) : connProb μ i j * connProb μ j k ≤ connProb μ i k := by
  have hy := twoAnchorY_nonneg (subset_closure ((hyperLaws_subset_finiteImageLaws _)
    (bondLaws_subset_hyperLaws _ hμ))) j i k
  rw [twoAnchorY_def, connProb_comm μ k j] at hy
  exact sub_nonneg.mp hy

/-- Three successive factors within `δ` of a common bias have product within `3δ` of its cube. -/
theorem three_mul_sub_cube_le {x y z r δ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hx' : |x - r| ≤ δ) (hy' : |y - r| ≤ δ) (hz' : |z - r| ≤ δ) :
    |x * y * z - r ^ 3| ≤ 3 * δ := by
  have h₁ : |x * y - r * r| ≤ δ + δ :=
    (abs_mul_sub_mul_le_of_abs_le_one (by rw [abs_of_nonneg hy.1]; exact hy.2)
      (by rw [abs_of_nonneg hr.1]; exact hr.2)).trans (add_le_add hx' hy')
  rw [pow_succ, sq]
  refine (abs_mul_sub_mul_le_of_abs_le_one (by rw [abs_of_nonneg hz.1]; exact hz.2)
    (by rw [abs_of_nonneg (mul_nonneg hr.1 hr.1), ← sq]; exact pow_le_one₀ hr.1 hr.2)).trans ?_
  exact (add_le_add h₁ hz').trans_eq (by ring)

private theorem clip_gap {x y z r u ξ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hc : 1 / 2 ≤ 1 - r ^ 3) (ha : |(1 - r) * r ^ 2| ≤ 1 / 100)
    (hp : x * y * z ≤ r ^ 3 + (1 - r ^ 3) * u) (hξ : 0 ≤ ξ)
    (hx' : |x - (r + (1 - r) * r ^ 2 * u)| ≤ 2 * ξ)
    (hy' : |y - (r + (1 - r) * r ^ 2 * u)| ≤ 2 * ξ)
    (hz' : |z - (r + (1 - r) * r ^ 2 * u)| ≤ 2 * ξ) :
    |u - max 0 u| ≤ 16 * ξ := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_right hu, sub_self, abs_zero]; positivity
  have h (p : ℝ) (he : |p - (r + (1 - r) * r ^ 2 * u)| ≤ 2 * ξ) :
      |p - r| ≤ 2 * ξ + 1 / 100 * |u| := by
    refine (abs_sub_le p (r + (1 - r) * r ^ 2 * u) r).trans (add_le_add he ?_)
    rw [add_sub_cancel_left, abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have hd := (abs_le.mp (three_mul_sub_cube_le hr hy hz (h x hx') (h y hy') (h z hz'))).1
  rw [max_eq_left hu, sub_zero, abs_of_nonpos hu]
  rw [abs_of_nonpos hu] at hd
  linarith only [hd, hp, mul_le_mul_of_nonpos_right hc hu, hξ]

private theorem raw_error {p a b t c ξ : ℝ} (hc : 1 / 2 ≤ c) (hξ : 0 ≤ ξ)
    (h : (c * p - (a * c + b * t)) ^ 2 ≤ ξ ^ 2) :
    |p - (a + b * (t / c))| ≤ 2 * ξ := by
  have hc' : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have he : c * (p - (a + b * (t / c))) = c * p - (a * c + b * t) := by
    field_simp
  have hh := abs_le_of_sq_le_sq h hξ
  rw [← he, abs_mul, abs_of_pos hc'] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hc (abs_nonneg (p - (a + b * (t / c))))]

private theorem clipped_error {p a b u ξ : ℝ} (hb : |b| ≤ 1)
    (he : |p - (a + b * u)| ≤ 2 * ξ) (hg : |u - max 0 u| ≤ 16 * ξ) :
    |p - (a + b * max 0 u)| ≤ 18 * ξ := by
  refine (abs_sub_le p (a + b * u) _).trans ((add_le_add he ?_).trans_eq
    (show 2 * ξ + 16 * ξ = 18 * ξ by ring))
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans hg

private theorem five_residuals {a b c d e s : ℝ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 ≤ s) :
    a ^ 2 ≤ s ∧ b ^ 2 ≤ s ∧ c ^ 2 ≤ s ∧ d ^ 2 ≤ s ∧ e ^ 2 ≤ s := by
  have h₁ := (le_add_of_nonneg_right (sq_nonneg e)).trans h
  have h₂ := (le_add_of_nonneg_right (sq_nonneg d)).trans h₁
  have h₃ := (le_add_of_nonneg_right (sq_nonneg c)).trans h₂
  exact ⟨(le_add_of_nonneg_right (sq_nonneg b)).trans h₃,
    (le_add_of_nonneg_left (sq_nonneg a)).trans h₃,
    (le_add_of_nonneg_left (by positivity)).trans h₂,
    (le_add_of_nonneg_left (by positivity)).trans h₁,
    (le_add_of_nonneg_left (by positivity)).trans h⟩

private theorem conn_diag {ν : Setoid (Fin 4) → ℝ} (hs : ∑ π, ν π = 1) (i : Fin 4) :
    connProb ν i i = 1 := by
  rw [connProb_def, show {π : Setoid (Fin 4) | π i i} = Set.univ from
    Set.eq_univ_of_forall fun π => π.refl' _, lawProb_univ, hs]

private theorem six_pairs {ν ρ : Setoid (Fin 4) → ℝ} (hν : ∑ π, ν π = 1) (hρ : ∑ π, ρ π = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (h01 : |connProb ν 0 1 - connProb ρ 0 1| ≤ δ)
    (h12 : |connProb ν 1 2 - connProb ρ 1 2| ≤ δ) (h23 : |connProb ν 2 3 - connProb ρ 2 3| ≤ δ)
    (h02 : |connProb ν 0 2 - connProb ρ 0 2| ≤ δ) (h13 : |connProb ν 1 3 - connProb ρ 1 3| ≤ δ)
    (h03 : |connProb ν 0 3 - connProb ρ 0 3| ≤ δ) (i j : Fin 4) :
    |connProb ν i j - connProb ρ i j| ≤ δ := by
  have diag (k) : |connProb ν k k - connProb ρ k k| ≤ δ := by
    rwa [conn_diag hν, conn_diag hρ, sub_self, abs_zero]
  have flip {a b} (h : |connProb ν a b - connProb ρ a b| ≤ δ) :
      |connProb ν b a - connProb ρ b a| ≤ δ := by
    rwa [connProb_comm ν, connProb_comm ρ]
  fin_cases i <;> fin_cases j
  exacts [diag _, h01, h02, h03, flip h01, diag _, h12, h13, flip h02, flip h12, diag _, h23,
    flip h03, flip h13, flip h23, diag _]

private theorem square_approx {ν : Setoid (Fin 4) → ℝ} (hν : ν ∈ bondLaws (Fin 4))
    {r ξ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 100)) (hξ : 0 ≤ ξ)
    (hend : connProb ν 0 3 < 1 / 32) (he : squareError r (connProb ν) ≤ ξ ^ 2) :
    ∃ t ∈ Set.Icc (0 : ℝ) (1 / 16), ∀ i j,
      |connProb ν i j - connProb (bondSquareLaw ![r, r, r, t]) i j| ≤ 18 * ξ := by
  let u := (connProb ν 0 3 - r ^ 3) / (1 - r ^ 3)
  have hr₀ := hr.1
  have hr₁ : r ≤ 1 := hr.2.trans (by norm_num)
  have hc : 1 / 2 ≤ 1 - r ^ 3 := by
    linarith only [pow_le_of_le_one hr₀ hr₁ (by decide : 3 ≠ (0 : ℕ)), hr.2]
  have hc' : 0 < 1 - r ^ 3 := lt_of_lt_of_le (by norm_num) hc
  have hu : connProb ν 0 3 = r ^ 3 + (1 - r ^ 3) * u := by
    rw [show (1 - r ^ 3) * u = connProb ν 0 3 - r ^ 3 from mul_div_cancel₀ _ hc'.ne',
      add_sub_cancel]
  have ha : |(1 - r) * r ^ 2| ≤ 1 / 100 := by
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hr₁) (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ hr₀)).trans
      ((pow_le_of_le_one hr₀ hr₁ (by decide : 2 ≠ (0 : ℕ))).trans hr.2)
  have hb : |r * (1 - r ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hr₀ (sub_nonneg.mpr (pow_le_one₀ hr₀ hr₁)))]
    exact (mul_le_of_le_one_right hr₀ (sub_le_self _ (sq_nonneg _))).trans hr₁
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := five_residuals he
  have ha₁ := raw_error hc hξ h₁
  have ha₂ := raw_error hc hξ h₂
  have ha₃ := raw_error hc hξ h₃
  have hp := connProb_mem_Icc_of_mem_bondClosure (bondLaws_subset_bondClosure _ hν)
  have hchain := (mul_le_mul_of_nonneg_right (chain_le hν 0 1 2) (hp 2 3).1).trans
    ((chain_le hν 0 2 3).trans_eq hu)
  have hg := clip_gap ⟨hr₀, hr₁⟩ (hp 1 2) (hp 2 3) hc ha hchain hξ ha₁ ha₂ ha₃
  refine ⟨max 0 u, ⟨le_max_left _ _, max_le (by norm_num) ((div_le_iff₀ hc').mpr ?_)⟩, ?_⟩
  · linarith only [hend, hc, pow_nonneg hr₀ 3]
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := connProb_bondSquareLaw_three_eq r (max 0 u)
  have ha' : |(1 - r) * r ^ 2| ≤ 1 := ha.trans (by norm_num)
  refine six_pairs (sum_eq_one_of_mem_bondClosure (bondLaws_subset_bondClosure _ hν))
    (sum_bondSquareLaw _) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e₁]; exact clipped_error ha' ha₁ hg
  · rw [e₂]; exact clipped_error ha' ha₂ hg
  · rw [e₃]; exact clipped_error ha' ha₃ hg
  · rw [e₄]; exact clipped_error hb (raw_error hc hξ h₄) hg
  · rw [e₅]; exact clipped_error hb (raw_error hc hξ h₅) hg
  · rw [e₆]
    exact clipped_error (by rw [abs_of_pos hc']; exact sub_le_self _ (pow_nonneg hr₀ 3))
      (by rw [← hu, sub_self, abs_zero]; positivity) hg

namespace StepTemplate.Checks

variable {G : StepGeom} {T : StepTemplate G} {ε : ℚ} {μ : G.PreLaw}

/-- Simultaneous approximation of all six readings by a weak square, for one path. -/
theorem clipped (h : T.Checks ε μ) (a : G.PPath) :
    ∃ r : Fin 4 → ℝ, (∀ i, r i ∈ Set.Icc (0 : ℝ) (1 / 16)) ∧
      (∀ i : Fin 3, r i.castSucc = T.bias (G.tau μ) a) ∧ ∀ i j,
      |connProb (lawComap (G.quad a) μ) i j - connProb (bondSquareLaw r) i j| ≤
        18 * Real.sqrt (T.pathError μ) := by
  have he : squareError (T.bias (G.tau μ) a) (connProb (lawComap (G.quad a) μ)) ≤
      Real.sqrt (T.pathError μ) ^ 2 := by
    rw [Real.sq_sqrt (T.pathError_nonneg _)]
    have hfun : connProb (lawComap (G.quad a) μ) =
        fun i j => connProb μ (G.quad a i) (G.quad a j) :=
      funext fun i => funext fun j => connProb_lawComap _ _ _ _
    rw [hfun]
    exact single_le_sum (f := fun b => squareError (T.bias (G.tau μ) b)
      (fun i j => connProb μ (G.quad b i) (G.quad b j)))
      (fun _ _ => squareError_nonneg _ _) (mem_univ a)
  have hr := T.bias_mem_Icc h.tau_mem a
  obtain ⟨t, ht, hc⟩ := square_approx (lawComap_mem_bondLaws (G.quad a) h.bond) hr
    (Real.sqrt_nonneg _) (by rw [connProb_lawComap]; exact h.end_lt a) he
  have hr' : T.bias (G.tau μ) a ∈ Set.Icc (0 : ℝ) (1 / 16) := ⟨hr.1, hr.2.trans (by norm_num)⟩
  refine ⟨_, ?_, ?_, hc⟩
  · intro i; fin_cases i; exacts [hr', hr', hr', ht]
  · intro i; fin_cases i <;> rfl

private theorem forbidden_one (h : T.Checks ε μ) (a : G.PPath)
    (hs : 18 * Real.sqrt (T.pathError μ) ≤ 1 / 32) :
    lawProb μ (Setoid.comap (G.quad a) ⁻¹' (diagBlockEvent 1 3 0 2 ∪ diagBlockEvent 2 0 1 3)) ≤
      180 * Real.sqrt (T.pathError μ) := by
  obtain ⟨r, hr, -, hc⟩ := h.clipped a
  have hν := lawComap_mem_bondLaws (G.quad a) h.bond
  have hd := weakSquare_diagBlock_le (subset_closure (bondLaws_subset_hyperLaws _ hν)) hr
    (by positivity) hs hc
  have hnn := nonneg_of_mem_bondClosure (bondLaws_subset_bondClosure _ hν)
  exact (lawProb_lawComap (G.quad a) μ _).symm.le.trans
    ((lawProb_union_le hnn _ _).trans (hd.trans_eq (by ring)))

/-- A uniform forbidden-mass bound, including charts with a large square error. -/
theorem forbidden_le (h : T.Checks ε μ) :
    lawProb μ G.forbiddenEvent ≤ (576 + Fintype.card G.PPath * 180 : ℝ) *
      Real.sqrt (T.pathError μ) := by
  have hcl := bondLaws_subset_bondClosure _ h.bond
  rw [add_mul, mul_assoc]
  rcases le_total (18 * Real.sqrt (T.pathError μ)) (1 / 32) with hs | hs
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    unfold StepGeom.forbiddenEvent
    refine (lawProb_iUnion_le (nonneg_of_mem_bondClosure hcl) _).trans ?_
    refine (sum_le_sum fun a _ => h.forbidden_one a hs).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  · refine (lawProb_mem_Icc_of_mem_bondClosure hcl _).2.trans
      (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    linarith only [hs]

end StepTemplate.Checks

end Percolation.BondPair
