/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Covariance
public import PosetLaws.Tools.Probability.IsotonicDual
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Isotonic projection on a Boolean cube and its covariance contraction

Tool on Mathlib and BernoulliCube. Outline: GUIDE.md §6.5,
the probabilistic toolbox of the display construction.

Statement in words: on the cube `ι → Bool` with a full-support Bernoulli product, every real
function `y` has a unique least-squares projection `isoProj p y` onto the closed convex cone of
increasing functions. The residual `y - isoProj p y` has nonpositive inner product with every
function that is increasing on each level set of the projection, and zero inner product with
every function of the projection; in particular the projection keeps the mean. The projection is
increasing in the data, commutes with adding constants and with nonnegative scaling, fixes
increasing data and sends decreasing data to their mean. Data at most `M` that equal `M` on an
upper set project to `M` there; dually for lower sets.

**Covariance contraction.** For increasing `f, g, u` and `H = isoProj p (f - g)`:
  `cov(f - g, u) ≤ cov(H, u) ≤ cov(f, u)` and `0 ≤ cov(H, u)`.
The lower bound is the variational inequality; the upper bound rests on a dual test on tied
levels: for an up-set `U` there is a `[0,1]`-valued `w`, decreasing on each level of `H`, with
`E w = P(U)`, `E[r w] ≤ E[r 1_U]` for every `r` increasing on each level, and
`E[g w] ≥ E g · P(U)` for every increasing `g`; `w(x)` is the probability that `x` is kept by a
rank scan of the comparability matrix of the interval `[x ⊓ Y, x ⊔ Y]`, `Y` an independent copy.
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `v` is a least-squares projection of `y` onto the increasing functions. -/
def IsIsoProj (p : ι → ℝ) (y v : (ι → Bool) → ℝ) : Prop :=
  Monotone v ∧ ∀ w : (ι → Bool) → ℝ, Monotone w →
    bernExp p (fun x => (y x - v x) ^ 2) ≤ bernExp p (fun x => (y x - w x) ^ 2)

/-- The least-squares projection of `y` onto the cone of increasing functions (isotonic
regression) for the Bernoulli product with success probabilities `p`. -/
noncomputable def isoProj (p : ι → ℝ) (y : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  Classical.epsilon (IsIsoProj p y)

variable {p : ι → ℝ}

/-! ### Existence, uniqueness and characterizations -/

/-- A projection exists: minimize over the compact set of increasing functions with values
between the extreme values of `y`, to which truncation moves every competitor closer. -/
theorem exists_isIsoProj (hp : IsBias p) (y : (ι → Bool) → ℝ) : ∃ v, IsIsoProj p y v := by
  obtain ⟨a, b, hab, hyb⟩ : ∃ a b : ℝ, a ≤ b ∧ ∀ x, a ≤ y x ∧ y x ≤ b := by
    have hS : 0 ≤ ∑ x, |y x| := Finset.sum_nonneg fun x _ => abs_nonneg _
    refine ⟨-∑ x, |y x|, ∑ x, |y x|, by linarith, fun x => ?_⟩
    have h1 := Finset.single_le_sum (f := fun x => |y x|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ x)
    constructor <;> linarith [neg_abs_le (y x), le_abs_self (y x)]
  have hK : IsCompact ({v : (ι → Bool) → ℝ | Monotone v} ∩
      Set.pi Set.univ fun _ => Set.Icc a b) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_left isClosed_monotone
  have hcont :
      Continuous fun v : (ι → Bool) → ℝ => bernExp p (fun x => (y x - v x) ^ 2) := by
    unfold bernExp
    fun_prop
  have hne : ({v : (ι → Bool) → ℝ | Monotone v} ∩
      Set.pi Set.univ fun _ => Set.Icc a b).Nonempty :=
    ⟨fun _ => a, monotone_const, fun x _ => ⟨le_rfl, hab⟩⟩
  obtain ⟨v, hvC, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  refine ⟨v, hvC.1, fun w hw => ?_⟩
  have hw'C : (fun x => max a (min b (w x))) ∈
      {v : (ι → Bool) → ℝ | Monotone v} ∩ Set.pi Set.univ fun _ => Set.Icc a b := by
    refine ⟨fun s t hst => ?_, fun x _ => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩
    exact max_le_max le_rfl (min_le_min le_rfl (hw hst))
  have hle := isMinOn_iff.mp hmin _ hw'C
  have key : ∀ x, (y x - max a (min b (w x))) ^ 2 ≤ (y x - w x) ^ 2 := by
    intro x
    obtain ⟨h1, h2⟩ := hyb x
    simp only [max_def, min_def]
    split_ifs <;> nlinarith
  exact le_trans hle (bernExp_mono hp key)

/-- Under full support two projections coincide (strict convexity at their midpoint). -/
theorem IsIsoProj.eq (hp : FullSupport p) {y v₁ v₂ : (ι → Bool) → ℝ} (h₁ : IsIsoProj p y v₁)
    (h₂ : IsIsoProj p y v₂) : v₁ = v₂ := by
  have hb := hp.isBias
  have hm : Monotone (fun x => (v₁ x + v₂ x) / 2) := fun s t hst => by
    change (v₁ s + v₂ s) / 2 ≤ (v₁ t + v₂ t) / 2
    linarith [h₁.1 hst, h₂.1 hst]
  have hA : bernExp p (fun x => (y x - v₁ x) ^ 2) ≤ bernExp p (fun x => (y x - v₂ x) ^ 2) :=
    h₁.2 v₂ h₂.1
  have hB : bernExp p (fun x => (y x - v₂ x) ^ 2) ≤ bernExp p (fun x => (y x - v₁ x) ^ 2) :=
    h₂.2 v₁ h₁.1
  have hM : bernExp p (fun x => (y x - v₁ x) ^ 2) ≤
      bernExp p (fun x => (y x - (v₁ x + v₂ x) / 2) ^ 2) := h₁.2 _ hm
  have e : bernExp p (fun x => (y x - (v₁ x + v₂ x) / 2) ^ 2) =
      1 / 2 * bernExp p (fun x => (y x - v₁ x) ^ 2) +
        1 / 2 * bernExp p (fun x => (y x - v₂ x) ^ 2) -
        1 / 4 * bernExp p (fun x => (v₁ x - v₂ x) ^ 2) := by
    rw [← bernExp_const_mul, ← bernExp_const_mul, ← bernExp_add, ← bernExp_const_mul,
      ← bernExp_sub]
    exact bernExp_congr p fun x => by ring
  have hC : 0 ≤ bernExp p (fun x => (v₁ x - v₂ x) ^ 2) :=
    bernExp_nonneg hb fun x => sq_nonneg _
  have hC0 : bernExp p (fun x => (v₁ x - v₂ x) ^ 2) = 0 :=
    le_antisymm (by linarith) hC
  funext x
  have h0 := eq_zero_of_bernExp_eq_zero hp (f := fun x => (v₁ x - v₂ x) ^ 2)
    (fun x => sq_nonneg _) hC0 x
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)

/-- An increasing `v` whose residual is orthogonal to `v` and has nonpositive inner product with
every increasing function is a projection. -/
theorem isIsoProj_of_variational (hp : IsBias p) {y v : (ι → Bool) → ℝ} (hv : Monotone v)
    (h0 : bernExp p (fun x => (y x - v x) * v x) = 0)
    (h : ∀ w : (ι → Bool) → ℝ, Monotone w → bernExp p (fun x => (y x - v x) * w x) ≤ 0) :
    IsIsoProj p y v := by
  refine ⟨hv, fun w hw => ?_⟩
  have e : bernExp p (fun x => (y x - w x) ^ 2) =
      bernExp p (fun x => (y x - v x) ^ 2) +
        2 * (bernExp p (fun x => (y x - v x) * v x) - bernExp p (fun x => (y x - v x) * w x)) +
        bernExp p (fun x => (v x - w x) ^ 2) := by
    rw [← bernExp_sub, ← bernExp_const_mul, ← bernExp_add, ← bernExp_add]
    exact bernExp_congr p fun x => by ring
  have h1 := h w hw
  have h2 : 0 ≤ bernExp p (fun x => (v x - w x) ^ 2) :=
    bernExp_nonneg hp fun x => sq_nonneg _
  linarith

/-- Existence: `isoProj p y` is a projection. -/
theorem isIsoProj_isoProj (hp : FullSupport p) (y : (ι → Bool) → ℝ) :
    IsIsoProj p y (isoProj p y) :=
  Classical.epsilon_spec (exists_isIsoProj hp.isBias y)

theorem monotone_isoProj (hp : FullSupport p) (y : (ι → Bool) → ℝ) :
    Monotone (isoProj p y) :=
  (isIsoProj_isoProj hp y).1

/-- Uniqueness. -/
theorem isoProj_eq_of_isIsoProj (hp : FullSupport p) {y v : (ι → Bool) → ℝ}
    (h : IsIsoProj p y v) : isoProj p y = v :=
  (isIsoProj_isoProj hp y).eq hp h

/-- The variational characterization: an increasing `v` whose residual is orthogonal to `v`
and has nonpositive inner product with every increasing function is the projection. -/
theorem isoProj_eq_of_variational (hp : FullSupport p) {y v : (ι → Bool) → ℝ}
    (hv : Monotone v) (h0 : bernExp p (fun x => (y x - v x) * v x) = 0)
    (h : ∀ w : (ι → Bool) → ℝ, Monotone w → bernExp p (fun x => (y x - v x) * w x) ≤ 0) :
    isoProj p y = v :=
  isoProj_eq_of_isIsoProj hp (isIsoProj_of_variational hp.isBias hv h0 h)

/-- The variational inequality for tests increasing on each level set of the projection. -/
theorem bernExp_sub_isoProj_mul_le_of_levels (hp : FullSupport p) (y : (ι → Bool) → ℝ)
    {v : (ι → Bool) → ℝ}
    (hv : ∀ x x', x ≤ x' → isoProj p y x = isoProj p y x' → v x ≤ v x') :
    bernExp p (fun x => (y x - isoProj p y x) * v x) ≤ 0 := by
  have hmon0 := monotone_isoProj hp y
  -- optimality of `isoProj p y` against the perturbation `isoProj p y + ε v`
  have hopt : ∀ ε : ℝ, 0 < ε → Monotone (fun x => isoProj p y x + ε * v x) →
      2 * bernExp p (fun x => (y x - isoProj p y x) * v x) ≤
        ε * bernExp p (fun x => v x ^ 2) := by
    intro ε hε hm
    have h : bernExp p (fun x => (y x - isoProj p y x) ^ 2) ≤
        bernExp p (fun x => (y x - (isoProj p y x + ε * v x)) ^ 2) :=
      (isIsoProj_isoProj hp y).2 _ hm
    have e : bernExp p (fun x => (y x - (isoProj p y x + ε * v x)) ^ 2) =
        bernExp p (fun x => (y x - isoProj p y x) ^ 2 -
          ε * (2 * ((y x - isoProj p y x) * v x)) + ε ^ 2 * v x ^ 2) :=
      bernExp_congr p fun x => by ring
    rw [e] at h
    simp only [bernExp_add, bernExp_sub, bernExp_const_mul] at h
    refine le_of_mul_le_mul_left ?_ hε
    linarith [show ε ^ 2 * bernExp p (fun x => v x ^ 2) =
      ε * (ε * bernExp p (fun x => v x ^ 2)) by ring]
  -- for small `ε > 0`, `isoProj p y + ε v` is increasing (finitely many pairs)
  have hmono : ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0),
      Monotone (fun x => isoProj p y x + ε * v x) := by
    have key : ∀ x x' : (ι → Bool), ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0),
        x ≤ x' → isoProj p y x + ε * v x ≤ isoProj p y x' + ε * v x' := by
      intro x x'
      by_cases hxx : x ≤ x'
      · by_cases hPe : isoProj p y x = isoProj p y x'
        · filter_upwards [eventually_mem_nhdsWithin] with ε hε
          intro _
          linarith [mul_le_mul_of_nonneg_left (hv x x' hxx hPe) (Set.mem_Ioi.1 hε).le]
        · have hc : Continuous fun ε : ℝ => ε * (v x - v x') := by fun_prop
          have h0 : (0:ℝ) * (v x - v x') < isoProj p y x' - isoProj p y x := by
            rw [zero_mul, sub_pos]
            exact lt_of_le_of_ne (hmon0 hxx) hPe
          have hev := hc.continuousAt.eventually_lt continuousAt_const h0
          filter_upwards [hev.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
            with ε hε1 _
          intro _
          rw [mul_sub] at hε1
          linarith
      · exact Filter.Eventually.of_forall fun _ h => absurd h hxx
    filter_upwards [Filter.eventually_all.2 fun x => Filter.eventually_all.2 (key x)] with ε hε
    intro a b hab
    exact hε a b hab
  -- the limit `ε → 0+` of the optimality inequality
  have hlim : Filter.Tendsto (fun ε : ℝ => ε * bernExp p (fun x => v x ^ 2))
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous fun ε : ℝ => ε * bernExp p (fun x => v x ^ 2) := by fun_prop
    have := hc.tendsto (0:ℝ)
    simp only [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : 2 * bernExp p (fun x => (y x - isoProj p y x) * v x) ≤ 0 :=
    ge_of_tendsto hlim (by
      filter_upwards [hmono, eventually_mem_nhdsWithin] with ε hm hε
      exact hopt ε (Set.mem_Ioi.1 hε) hm)
  linarith

/-- The variational inequality for increasing tests. -/
theorem bernExp_sub_isoProj_mul_le (hp : FullSupport p) (y : (ι → Bool) → ℝ)
    {w : (ι → Bool) → ℝ} (hw : Monotone w) :
    bernExp p (fun x => (y x - isoProj p y x) * w x) ≤ 0 :=
  bernExp_sub_isoProj_mul_le_of_levels hp y (fun _ _ h _ => hw h)

/-- The residual is orthogonal to every function of the projection. -/
theorem bernExp_sub_isoProj_mul_comp (hp : FullSupport p) (y : (ι → Bool) → ℝ) (ψ : ℝ → ℝ) :
    bernExp p (fun x => (y x - isoProj p y x) * ψ (isoProj p y x)) = 0 := by
  have h₁ := bernExp_sub_isoProj_mul_le_of_levels hp y (v := fun x => ψ (isoProj p y x))
    (fun x x' _ he => by rw [he])
  have h₂ := bernExp_sub_isoProj_mul_le_of_levels hp y (v := fun x => -ψ (isoProj p y x))
    (fun x x' _ he => by rw [he])
  have e : bernExp p (fun x => (y x - isoProj p y x) * -ψ (isoProj p y x)) =
      -bernExp p (fun x => (y x - isoProj p y x) * ψ (isoProj p y x)) := by
    rw [← bernExp_neg]
    exact bernExp_congr p fun x => by ring
  linarith

/-- The projection keeps the mean. -/
theorem bernExp_isoProj (hp : FullSupport p) (y : (ι → Bool) → ℝ) :
    bernExp p (isoProj p y) = bernExp p y := by
  have h := bernExp_sub_isoProj_mul_comp hp y (fun _ => 1)
  simp only [mul_one] at h
  rw [bernExp_sub] at h
  linarith

/-! ### Order, constants, scaling -/

/-- Pointwise lattice inequality: replacing the pair `(a, b)` by `(min a b, max a b)` does not
increase the squared distances to `(s, t)` when `s ≤ t`. -/
theorem sq_min_max_le (a b s t : ℝ) (h : s ≤ t) :
    (s - min a b) ^ 2 + (t - max a b) ^ 2 ≤ (s - a) ^ 2 + (t - b) ^ 2 := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
  · rw [min_eq_right hab, max_eq_left hab]
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h)]

/-- The projection is increasing in the data. -/
theorem isoProj_mono (hp : FullSupport p) {y y' : (ι → Bool) → ℝ} (h : ∀ x, y x ≤ y' x)
    (x : ι → Bool) : isoProj p y x ≤ isoProj p y' x := by
  have hmin : Monotone (fun z => min (isoProj p y z) (isoProj p y' z)) :=
    fun a b hab => min_le_min (monotone_isoProj hp y hab) (monotone_isoProj hp y' hab)
  have hmax : Monotone (fun z => max (isoProj p y z) (isoProj p y' z)) :=
    fun a b hab => max_le_max (monotone_isoProj hp y hab) (monotone_isoProj hp y' hab)
  have hpt : ∀ z, (y z - min (isoProj p y z) (isoProj p y' z)) ^ 2 +
      (y' z - max (isoProj p y z) (isoProj p y' z)) ^ 2 ≤
        (y z - isoProj p y z) ^ 2 + (y' z - isoProj p y' z) ^ 2 :=
    fun z => sq_min_max_le _ _ _ _ (h z)
  have hsum := bernExp_mono hp.isBias hpt
  rw [bernExp_add, bernExp_add] at hsum
  have opt_v : bernExp p (fun z => (y z - isoProj p y z) ^ 2) ≤
      bernExp p (fun z => (y z - min (isoProj p y z) (isoProj p y' z)) ^ 2) :=
    (isIsoProj_isoProj hp y).2 _ hmin
  have opt_v' : bernExp p (fun z => (y' z - isoProj p y' z) ^ 2) ≤
      bernExp p (fun z => (y' z - max (isoProj p y z) (isoProj p y' z)) ^ 2) :=
    (isIsoProj_isoProj hp y').2 _ hmax
  have key : bernExp p (fun z => (y z - min (isoProj p y z) (isoProj p y' z)) ^ 2) ≤
      bernExp p (fun z => (y z - isoProj p y z) ^ 2) := by
    linarith
  have hproj : IsIsoProj p y (fun z => min (isoProj p y z) (isoProj p y' z)) :=
    ⟨hmin, fun w hw => le_trans key ((isIsoProj_isoProj hp y).2 w hw)⟩
  have heq := isoProj_eq_of_isIsoProj hp hproj
  have hx := congrFun heq x
  calc isoProj p y x = min (isoProj p y x) (isoProj p y' x) := hx
    _ ≤ isoProj p y' x := min_le_right _ _

theorem isoProj_add_const (hp : FullSupport p) (y : (ι → Bool) → ℝ) (c : ℝ) :
    isoProj p (fun x => y x + c) = fun x => isoProj p y x + c := by
  refine isoProj_eq_of_variational hp (fun x x' h => by
    have := monotone_isoProj hp y h
    linarith) ?_ ?_
  · rw [← bernExp_sub_isoProj_mul_comp hp y (fun t => t + c)]
    exact bernExp_congr p fun x => by ring
  · intro w hw
    rw [bernExp_congr p (g := fun x => (y x - isoProj p y x) * w x) fun x => by ring]
    exact bernExp_sub_isoProj_mul_le hp y hw

theorem isoProj_const_mul (hp : FullSupport p) (y : (ι → Bool) → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    isoProj p (fun x => c * y x) = fun x => c * isoProj p y x := by
  refine isoProj_eq_of_variational hp
    (fun x x' h => mul_le_mul_of_nonneg_left (monotone_isoProj hp y h) hc) ?_ ?_
  · rw [← bernExp_sub_isoProj_mul_comp hp y (fun t => c * c * t)]
    exact bernExp_congr p fun x => by ring
  · intro w hw
    rw [bernExp_congr p (g := fun x => c * ((y x - isoProj p y x) * w x)) fun x => by ring,
      bernExp_const_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc (bernExp_sub_isoProj_mul_le hp y hw)

theorem isoProj_of_monotone (hp : FullSupport p) {y : (ι → Bool) → ℝ} (hy : Monotone y) :
    isoProj p y = y := by
  refine isoProj_eq_of_isIsoProj hp ⟨hy, fun w _ => ?_⟩
  rw [bernExp_congr p (g := fun _ => 0) fun x => by ring, bernExp_const]
  exact bernExp_nonneg hp.isBias fun x => sq_nonneg _

/-- Decreasing data project to their mean. -/
theorem isoProj_of_antitone (hp : FullSupport p) {y : (ι → Bool) → ℝ} (hy : Antitone y) :
    isoProj p y = fun _ => bernExp p y := by
  refine isoProj_eq_of_variational hp (fun _ _ _ => le_rfl) ?_ ?_
  · rw [bernExp_congr p (g := fun x => bernExp p y * (y x - bernExp p y)) fun x => by ring,
      bernExp_const_mul, bernExp_sub, bernExp_const, sub_self, mul_zero]
  · intro w hw
    have h := bernCov_nonpos hp.isBias hw hy
    rw [bernCov_comm, bernCov_eq_bernExp_sub_mul] at h
    simpa using h

/-! ### Pinning the projection on an upper or lower set -/

/-- An increasing function pointwise at least as close to the data as the projection is the
projection. -/
theorem isoProj_eq_of_sq_sub_le (hp : FullSupport p) {y w : (ι → Bool) → ℝ} (hw : Monotone w)
    (h : ∀ x, (y x - w x) ^ 2 ≤ (y x - isoProj p y x) ^ 2) : isoProj p y = w :=
  isoProj_eq_of_isIsoProj hp
    ⟨hw, fun _ hu => (bernExp_mono hp.isBias h).trans ((isIsoProj_isoProj hp y).2 _ hu)⟩

/-- If the data are at most `M` and equal `M` on an upper set, the projection equals `M`
there. -/
theorem isoProj_eq_of_le_of_eq (hp : FullSupport p) {y : (ι → Bool) → ℝ} {M : ℝ}
    (hy : ∀ x, y x ≤ M) {U : (ι → Bool) → Bool} (hU : Monotone U)
    (hyU : ∀ x, U x = true → y x = M) {x : ι → Bool} (hx : U x = true) : isoProj p y x = M := by
  have hM z : isoProj p y z ≤ M := by
    simpa [isoProj_of_monotone hp monotone_const] using isoProj_mono hp (y' := fun _ => M) hy z
  rw [isoProj_eq_of_sq_sub_le hp (w := fun z => if U z then M else isoProj p y z)]
  · simp [hx]
  · intro a b hab
    have := hU hab
    cases ha : U a <;> cases hb : U b <;> simp_all [Bool.le_iff_imp, monotone_isoProj hp y hab]
  · intro z
    split_ifs with hz
    · simpa [hyU z hz] using sq_nonneg (M - isoProj p y z)
    · exact le_rfl

/-- If the data are at least `M` and equal `M` on a lower set, the projection equals `M`
there. -/
theorem isoProj_eq_of_ge_of_eq (hp : FullSupport p) {y : (ι → Bool) → ℝ} {M : ℝ}
    (hy : ∀ x, M ≤ y x) {U : (ι → Bool) → Bool} (hU : Monotone U)
    (hyU : ∀ x, U x = false → y x = M) {x : ι → Bool} (hx : U x = false) :
    isoProj p y x = M := by
  have hM z : M ≤ isoProj p y z := by
    simpa [isoProj_of_monotone hp monotone_const] using isoProj_mono hp (y := fun _ => M) hy z
  rw [isoProj_eq_of_sq_sub_le hp (w := fun z => if U z then isoProj p y z else M)]
  · simp [hx]
  · intro a b hab
    have := hU hab
    cases ha : U a <;> cases hb : U b <;> simp_all [Bool.le_iff_imp, monotone_isoProj hp y hab]
  · intro z
    split_ifs with hz
    · exact le_rfl
    · simpa [hyU z (by simpa using hz)] using sq_nonneg (M - isoProj p y z)

/-! ### Covariance contraction -/

/-- Lower comparison: `cov(f - g, u) ≤ cov(isoProj (f - g), u)` for increasing `u`. -/
theorem bernCov_sub_le_bernCov_isoProj (hp : FullSupport p) (y : (ι → Bool) → ℝ)
    {u : (ι → Bool) → ℝ} (hu : Monotone u) : bernCov p y u ≤ bernCov p (isoProj p y) u := by
  have h₁ := bernCov_sub_left p y (isoProj p y) u
  have h₂ : bernCov p (fun x => y x - isoProj p y x) u =
      bernExp p (fun x => (y x - isoProj p y x) * u x) := by
    unfold bernCov
    rw [bernExp_sub, bernExp_isoProj hp, sub_self, zero_mul, sub_zero]
  have h₃ := bernExp_sub_isoProj_mul_le hp y hu
  linarith

theorem bernCov_isoProj_nonneg (hp : FullSupport p) (y : (ι → Bool) → ℝ)
    {u : (ι → Bool) → ℝ} (hu : Monotone u) : 0 ≤ bernCov p (isoProj p y) u :=
  bernCov_nonneg hp.isBias (monotone_isoProj hp y) hu

/-- The upper comparison against an up-set, by the dual test of `isoProj (f - g)`. -/
theorem bernExp_sub_isoProj_mul_indicator_nonneg (hp : FullSupport p) {f g : (ι → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) {U : Set (ι → Bool)} (hU : IsUpperSet U) :
    0 ≤ bernExp p (fun x => (f x - isoProj p (fun x => f x - g x) x) * U.indicator 1 x) -
      bernExp p (fun x => f x - isoProj p (fun x => f x - g x) x) * bernExp p (U.indicator 1) := by
  set y : (ι → Bool) → ℝ := fun x => f x - g x
  set H := isoProj p y
  set w := dualTest p U H
  set I : (ι → Bool) → ℝ := U.indicator 1
  have hH : Monotone H := monotone_isoProj hp y
  have d₁ : bernExp p (fun x => f x * w x) ≤ bernExp p (fun x => f x * I x) :=
    bernExp_mul_dualTest_le hp.isBias U H hf
  have d₂ : bernExp p (fun x => H x * w x) = bernExp p (fun x => H x * I x) :=
    bernExp_mul_dualTest_eq p U hH
  have d₃ : bernExp p g * bernExp p I ≤ bernExp p (fun x => g x * w x) :=
    le_bernExp_mul_dualTest hp.isBias hU H hg
  have d₄ : bernExp p (fun x => (y x - H x) * -w x) ≤ 0 :=
    bernExp_sub_isoProj_mul_le_of_levels hp y (v := fun x => -w x)
      (fun x x' hxx' he => neg_le_neg (dualTest_antitone_of_eq hp.isBias hH hxx' he))
  have e₁ : bernExp p (fun x => (f x - H x) * I x) =
      bernExp p (fun x => f x * I x) - bernExp p (fun x => H x * I x) := by
    rw [← bernExp_sub]
    exact bernExp_congr p fun x => by ring
  have e₂ : bernExp p (fun x => (y x - H x) * -w x) =
      bernExp p (fun x => H x * w x) + bernExp p (fun x => g x * w x) -
        bernExp p (fun x => f x * w x) := by
    rw [← bernExp_add, ← bernExp_sub]
    exact bernExp_congr p fun x => by simp only [y]; ring
  have e₃ : bernExp p (fun x => f x - H x) = bernExp p g := by
    rw [bernExp_sub, bernExp_isoProj hp, bernExp_sub]
    ring
  rw [e₁, e₃]
  linarith

/-- **Covariance contraction**: for increasing `f, g, u`,
`cov(isoProj (f - g), u) ≤ cov(f, u)`. -/
theorem bernCov_isoProj_sub_le (hp : FullSupport p) {f g u : (ι → Bool) → ℝ} (hf : Monotone f)
    (hg : Monotone g) (hu : Monotone u) :
    bernCov p (isoProj p (fun x => f x - g x)) u ≤ bernCov p f u := by
  set H := isoProj p (fun x => f x - g x)
  obtain ⟨m, hm⟩ : ∃ m, bernExp p (fun x => f x - H x) = m := ⟨_, rfl⟩
  have h := sum_mul_nonneg_of_threshold (fun x => bernWeight p x * (f x - H x - m)) u ?_ ?_
  · have e : bernCov p f u - bernCov p H u = ∑ x, bernWeight p x * (f x - H x - m) * u x := by
      rw [← bernCov_sub_left, bernCov_eq_bernExp_sub_mul, hm]
      unfold bernExp
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  · have e : ∑ x, bernWeight p x * (f x - H x - m) = bernExp p (fun x => f x - H x) - m := by
      simp only [bernExp, mul_sub, sum_sub_distrib, ← sum_mul, sum_bernWeight, one_mul]
    rw [e, hm, sub_self]
  · intro t
    have hG : IsUpperSet {x | t ≤ u x} := fun x y hxy hx => le_trans hx (hu hxy)
    have h₁ : 0 ≤ bernExp p (fun x => (f x - H x) * {x | t ≤ u x}.indicator 1 x) -
        m * bernExp p ({x | t ≤ u x}.indicator 1) := by
      rw [← hm]
      exact bernExp_sub_isoProj_mul_indicator_nonneg hp hf hg hG
    rw [sum_indicator_bernWeight_mul]
    have e : bernExp p (fun x => {x | t ≤ u x}.indicator 1 x * (f x - H x - m)) =
        bernExp p (fun x => (f x - H x) * {x | t ≤ u x}.indicator 1 x) -
          m * bernExp p ({x | t ≤ u x}.indicator 1) := by
      unfold bernExp
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e]
    linarith

/-- The contraction in the form used downstream, `(3)`: for increasing `f, g, V` and
`q = isoProj (f - g)`, `E q = E f - E g` and `0 ≤ E[(f - q) V] - E g · E V ≤ cov(g, V)`. -/
theorem contraction (hp : FullSupport p) {f g V : (ι → Bool) → ℝ} (hf : Monotone f)
    (hg : Monotone g) (hV : Monotone V) :
    bernExp p (isoProj p (fun x => f x - g x)) = bernExp p f - bernExp p g ∧
      0 ≤ bernExp p (fun x => (f x - isoProj p (fun x => f x - g x) x) * V x) -
          bernExp p g * bernExp p V ∧
      bernExp p (fun x => (f x - isoProj p (fun x => f x - g x) x) * V x) -
          bernExp p g * bernExp p V ≤ bernCov p g V := by
  set Q := isoProj p (fun x => f x - g x)
  have hm : bernExp p Q = bernExp p f - bernExp p g := by
    rw [bernExp_isoProj hp, bernExp_sub]
  have e : bernExp p (fun x => (f x - Q x) * V x) - bernExp p g * bernExp p V =
      bernCov p f V - bernCov p Q V := by
    rw [← bernCov_sub_left]
    unfold bernCov
    rw [bernExp_sub, hm]
    ring
  have h₁ := bernCov_isoProj_sub_le hp hf hg hV
  have h₂ := bernCov_sub_le_bernCov_isoProj hp (fun x => f x - g x) hV
  rw [bernCov_sub_left] at h₂
  refine ⟨hm, ?_, ?_⟩ <;> rw [e] <;> linarith

end PosetLaws.Tools
