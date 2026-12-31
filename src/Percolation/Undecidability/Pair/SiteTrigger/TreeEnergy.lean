/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Undecidability.Pair.SiteTrigger.Tree
public import BernoulliCube.Pinned
public import BernoulliCube.Covariance

/-!
# Conditioning on an explored prefix

We pin deterministic coordinates and compare ordinary energies of conditional expectations with
the variance. The martingale bound controls suppressed drift in absolute mean.
See `GUIDE.md` §10.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation.SiteTrigger

variable {E Tag : Type*} [Fintype E] [DecidableEq E]

/-- Deterministic edges `p e = 0` or `p e = 1`. -/
noncomputable def detSet (p : E → ℝ) : Finset E :=
  letI := Classical.dec
  univ.filter fun e => p e = 0 ∨ p e = 1

/-- Deterministic assignment `e ↦ decide (p e = 1)`. -/
noncomputable def detVal (p : E → ℝ) : E → Bool :=
  sureConfig p

omit [DecidableEq E] in
/-- A coordinate is deterministic exactly when its bias is zero or one. -/
theorem mem_detSet_iff (p : E → ℝ) (e : E) : e ∈ detSet p ↔ p e = 0 ∨ p e = 1 := by
  classical simp [detSet]

/-- Conditioning on `(detSet p, detVal p)` leaves every `bernExp p` unchanged. -/
theorem condOn_detSet (p : E → ℝ) (f : (E → Bool) → ℝ) :
    condOn p (detSet p) f (detVal p) = bernExp p f := by
  classical
  refine bernExp_congr_of_pinned fun y h0 h1 => congrArg f (funext fun e => ?_)
  by_cases he : e ∈ detSet p
  · rw [Finset.piecewise_eq_of_mem _ _ _ he]
    rcases (mem_detSet_iff p e).mp he with h | h
    · simp [detVal, sureConfig_apply, h, h0 e h]
    · simp [detVal, sureConfig_apply, h, h1 e h]
  · exact Finset.piecewise_eq_of_notMem _ _ _ he

/-- `condOn p S f v` equals `bernExp (condBias p S v) f`, where `condBias` pins `S` to `{0, 1}`.
-/
def condBias (p : E → ℝ) (S : Finset E) (v : E → Bool) : E → ℝ :=
  fun e => if e ∈ S then (if v e = true then 1 else 0) else p e

omit [Fintype E] in
/-- Pinning a set of coordinates preserves the bias bounds. -/
theorem isBias_condBias {p : E → ℝ} (hp : IsBias p) (S : Finset E) (v : E → Bool) :
    IsBias (condBias p S v) := fun e => by
  unfold condBias; split_ifs <;>
    [exact ⟨zero_le_one, le_rfl⟩; exact ⟨le_rfl, zero_le_one⟩; exact hp e]

/-- Conditioning is integration at the bias pinned to the observed word. -/
theorem condOn_eq_bernExp_condBias (p : E → ℝ) (S : Finset E) (v : E → Bool)
    (f : (E → Bool) → ℝ) : condOn p S f v = bernExp (condBias p S v) f := by
  rw [condOn_apply]
  have hdep : DependsOn (fun ω => f (S.piecewise v ω)) (↑S : Set E)ᶜ := by
    intro x y hxy
    refine congrArg f (funext fun i => ?_)
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, hxy i hi]
  refine (bernExp_congr_bias (q := condBias p S v) hdep
    (fun i hi => by simp [condBias, show i ∉ S from hi])).trans ?_
  refine bernExp_congr_of_pinned fun ω h0 h1 => congrArg f (funext fun i => ?_)
  by_cases hi : i ∈ S
  · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
    cases hv : v i
    · exact (h0 i (by simp [condBias, hi, hv])).symm
    · exact (h1 i (by simp [condBias, hi, hv])).symm
  · exact Finset.piecewise_eq_of_notMem _ _ _ hi

/-- On a monotone pair `f, g`, Harris's inequality on `Sᶜ` gives
`condOn p S f v * condOn p S g v ≤ condOn p S (f * g) v`. -/
theorem condOn_mul_le_condOn_mul {p : E → ℝ} (hp : IsBias p) (S : Finset E) (v : E → Bool)
    {f g : (E → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    condOn p S f v * condOn p S g v ≤ condOn p S (fun ω => f ω * g ω) v := by
  rw [condOn_eq_bernExp_condBias, condOn_eq_bernExp_condBias, condOn_eq_bernExp_condBias]
  have hcov := bernCov_nonneg (isBias_condBias hp S v) hf hg
  exact sub_nonneg.mp hcov

/-- **Variance bound starting from `(detSet p, detVal p)`**: `normEnergy ≤ bernCov p f f`. -/
theorem normEnergy_condOn_le_bernVar_det {p : E → ℝ} (hp : IsBias p) (f : (E → Bool) → ℝ)
    {t : ExpTree E Tag} (ht : t.Valid (detSet p)) :
    ExpTree.normEnergy p (fun S' v' => condOn p S' f v') (detSet p) (detVal p) t ≤
      bernCov p f f := by
  rw [ExpTree.normEnergy_condOn p f ht (detVal p), condOn_detSet, bernCov]
  have h1 : ExpTree.normExp p (fun S' v' => condOn p S' f v' ^ 2) (detSet p) (detVal p) t ≤
      ExpTree.normExp p (fun S' v' => condOn p S' (fun ω => f ω ^ 2) v') (detSet p) (detVal p) t :=
    ExpTree.normExp_mono hp (fun S' v' => sq_condOn_le hp S' f v') _ _ t
  rw [ExpTree.normExp_condOn p (fun ω => f ω ^ 2) ht (detVal p), condOn_detSet] at h1
  have hsq : bernExp p (fun ω => f ω ^ 2) = bernExp p (fun ω => f ω * f ω) :=
    bernExp_congr p fun ω => sq (f ω)
  rw [hsq] at h1; rw [sq]; linarith

/-- All expected cross-jumps of two increasing observables are nonnegative. -/
theorem normCovSum_condOn_nonneg {p : E → ℝ} (hp : IsBias p)
    {f g : (E → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g)
    (S : Finset E) (v : E → Bool) (t : ExpTree E Tag) :
    0 ≤ ExpTree.normCovSum p (fun S v => condOn p S f v) (fun S v => condOn p S g v) S v t := by
  induction t generalizing S v with
  | leaf => exact le_rfl
  | ord e lo hi ihlo ihhi | large e _ lo hi ihlo ihhi =>
    have huv : Function.update v e false ≤ Function.update v e true := fun x => by
      by_cases hx : x = e <;> simp [hx]
    have hq := sub_nonneg.mpr (hp e).2
    rw [ExpTree.normCovSum]
    exact add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (hp e).1 hq)
        (mul_nonneg (sub_nonneg.mpr (monotone_condOn hp _ hf huv))
          (sub_nonneg.mpr (monotone_condOn hp _ hg huv))))
      (mul_nonneg (hp e).1 (ihhi _ _))) (mul_nonneg hq (ihlo _ _))

/-- **Covariance bound starting from `(detSet p, detVal p)`**: for monotone `f, g`,
`normCovSum ≤ bernCov p f g` on any valid tree. -/
theorem normCovSum_condOn_le_bernCov_det {p : E → ℝ} (hp : IsBias p)
    {f g : (E → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g)
    {t : ExpTree E Tag} (ht : t.Valid (detSet p)) :
    ExpTree.normCovSum p (fun S' v' => condOn p S' f v') (fun S' v' => condOn p S' g v')
        (detSet p) (detVal p) t ≤ bernCov p f g := by
  rw [ExpTree.normCovSum_condOn p f g ht (detVal p), condOn_detSet, condOn_detSet, bernCov]
  have h1 := ExpTree.normExp_mono hp
    (fun S' v' => condOn_mul_le_condOn_mul hp S' v' hf hg) (detSet p) (detVal p) t
  rw [ExpTree.normExp_condOn p (fun ω => f ω * g ω) ht (detVal p), condOn_detSet] at h1
  linarith

/-- For a `{0, 1}`-valued indicator `f`, `bernCov p f f ≤ bernExp p f`. -/
theorem bernCov_self_le_bernExp {p : E → ℝ} (hp : IsBias p) {f : (E → Bool) → ℝ}
    (hf : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) : bernCov p f f ≤ bernExp p f := by
  rw [bernCov]
  have h1 : bernExp p (fun ω => f ω * f ω) ≤ bernExp p f :=
    bernExp_mono hp fun ω => mul_le_of_le_one_right (hf ω).1 (hf ω).2
  have h2 : 0 ≤ bernExp p f * bernExp p f := mul_self_nonneg _
  linarith

omit [Fintype E] in
/-- Ordinary energy of `1 - a` equals `ordEnergy a`. -/
theorem ordEnergy_one_sub (p : E → ℝ) (a : Finset E → (E → Bool) → ℝ)
    (S : Finset E) (v : E → Bool) (t : ExpTree E Tag) :
    ExpTree.ordEnergy p (fun S' v' => 1 - a S' v') S v t = ExpTree.ordEnergy p a S v t := by
  induction t generalizing S v with
  | leaf => rfl
  | ord e lo hi ihlo ihhi =>
    simp only [ExpTree.ordEnergy, ihlo, ihhi]
    have : (1 - a (insert e S) (Function.update v e true) -
        (1 - a (insert e S) (Function.update v e false))) ^ 2 =
        (a (insert e S) (Function.update v e true) -
          a (insert e S) (Function.update v e false)) ^ 2 := by ring
    rw [this]
  | large e _ lo hi ihlo ihhi => simp only [ExpTree.ordEnergy, ihlo, ihhi]

omit [Fintype E] in
/-- Ordinary energy of `a + b + c` is at most `3 * (ordEnergy a + ordEnergy b + ordEnergy c)`. -/
theorem ordEnergy_add3_le {p : E → ℝ} (hp : IsBias p) (a b c : Finset E → (E → Bool) → ℝ)
    (S : Finset E) (v : E → Bool) (t : ExpTree E Tag) :
    ExpTree.ordEnergy p (fun S' v' => a S' v' + b S' v' + c S' v') S v t ≤
      3 * (ExpTree.ordEnergy p a S v t + ExpTree.ordEnergy p b S v t +
        ExpTree.ordEnergy p c S v t) := by
  induction t generalizing S v with
  | leaf => simp [ExpTree.ordEnergy]
  | ord e lo hi ihlo ihhi =>
    simp only [ExpTree.ordEnergy]
    set da := a (insert e S) (Function.update v e true) -
      a (insert e S) (Function.update v e false)
    set db := b (insert e S) (Function.update v e true) -
      b (insert e S) (Function.update v e false)
    set dc := c (insert e S) (Function.update v e true) -
      c (insert e S) (Function.update v e false)
    have hsq : (a (insert e S) (Function.update v e true) +
        b (insert e S) (Function.update v e true) + c (insert e S) (Function.update v e true) -
        (a (insert e S) (Function.update v e false) +
          b (insert e S) (Function.update v e false) +
          c (insert e S) (Function.update v e false))) ^ 2 ≤
        3 * (da ^ 2 + db ^ 2 + dc ^ 2) := by
      have h1 : a (insert e S) (Function.update v e true) +
          b (insert e S) (Function.update v e true) + c (insert e S) (Function.update v e true) -
          (a (insert e S) (Function.update v e false) +
            b (insert e S) (Function.update v e false) +
            c (insert e S) (Function.update v e false)) = da + db + dc := by
              dsimp [da, db, dc]; ring
      rw [h1]
      nlinarith [sq_nonneg (da - db), sq_nonneg (da - dc), sq_nonneg (db - dc)]
    have hpe : 0 ≤ p e * (1 - p e) := mul_nonneg (hp e).1 (sub_nonneg.2 (hp e).2)
    have h0 := mul_le_mul_of_nonneg_left hsq hpe
    have h1 := mul_le_mul_of_nonneg_left
      (ihhi (S := insert e S) (v := Function.update v e true)) (hp e).1
    have h2 := mul_le_mul_of_nonneg_left
      (ihlo (S := insert e S) (v := Function.update v e false)) (sub_nonneg.2 (hp e).2)
    linarith
  | large e _ lo hi ihlo ihhi =>
    simp only [ExpTree.ordEnergy]
    have h1 := mul_le_mul_of_nonneg_left
      (ihhi (S := insert e S) (v := Function.update v e true)) (hp e).1
    have h2 := mul_le_mul_of_nonneg_left
      (ihlo (S := insert e S) (v := Function.update v e false)) (sub_nonneg.2 (hp e).2)
    linarith

/-- Finite AM-GM bound on suppressed martingale sums: if `|mult| ≤ 1`, `c > 0`, and
`supOrdEnergy p a S v t ≤ B`, then `supExp (|martingaleSum|) ≤ (c^2 + B) / (2 c)`. -/
def supMartingaleAbs (p : E → ℝ) (a : Finset E → (E → Bool) → ℝ)
    (mult : Finset E → (E → Bool) → List (E × Tag) → ℝ) :
    Finset E → (E → Bool) → List (E × Tag) → ℝ → ExpTree E Tag → ℝ
  | _, _, _, s, .leaf => |s|
  | S, v, U, s, .ord e lo hi =>
      let m := mult S v U
      let a1 := a (insert e S) (Function.update v e true)
      let a0 := a (insert e S) (Function.update v e false)
      let ap := p e * a1 + (1 - p e) * a0
      p e * supMartingaleAbs p a mult (insert e S) (Function.update v e true) U
          (s + m * (a1 - ap)) hi +
      (1 - p e) * supMartingaleAbs p a mult (insert e S) (Function.update v e false) U
          (s + m * (a0 - ap)) lo
  | S, v, U, s, .large e tag lo _ =>
      supMartingaleAbs p a mult (insert e S) (Function.update v e false) ((e, tag) :: U) s lo

omit [Fintype E] in
/-- A quadratic energy bound controls the mean absolute martingale transform. -/
theorem supMartingaleAbs_le {p : E → ℝ} (hp : IsBias p) (a : Finset E → (E → Bool) → ℝ)
    (mult : Finset E → (E → Bool) → List (E × Tag) → ℝ) (hmult : ∀ S v U, |mult S v U| ≤ 1)
    {c : ℝ} (hc : 0 < c) (S : Finset E) (v : E → Bool) (U : List (E × Tag)) (t : ExpTree E Tag) :
    supMartingaleAbs p a mult S v U 0 t ≤
      (c ^ 2 + ExpTree.supOrdEnergy p a S v t) / (2 * c) := by
  have hpt : ∀ (S' : Finset E) (v' : E → Bool) (U' : List (E × Tag)) (s : ℝ)
      (t' : ExpTree E Tag),
      supMartingaleAbs p a mult S' v' U' s t' ≤
        (c ^ 2 + ExpTree.supMartingaleSq p a mult S' v' U' s t') / (2 * c) := by
    intro S' v' U' s t'
    induction t' generalizing S' v' U' s with
    | leaf =>
      simp only [supMartingaleAbs, ExpTree.supMartingaleSq]
      rw [le_div_iff₀ (by positivity)]
      have h := sq_nonneg (|s| - c)
      rw [sub_sq, sq_abs] at h
      linarith
    | ord e lo hi ihlo ihhi =>
      simp only [supMartingaleAbs, ExpTree.supMartingaleSq]
      set m := mult S' v' U'
      set a1 := a (insert e S') (Function.update v' e true)
      set a0 := a (insert e S') (Function.update v' e false)
      set ap := p e * a1 + (1 - p e) * a0
      have hhi := mul_le_mul_of_nonneg_left
        (ihhi (insert e S') (Function.update v' e true) U' (s + m * (a1 - ap))) (hp e).1
      have hlo := mul_le_mul_of_nonneg_left
        (ihlo (insert e S') (Function.update v' e false) U' (s + m * (a0 - ap)))
        (sub_nonneg.2 (hp e).2)
      have hid : p e * ((c ^ 2 + ExpTree.supMartingaleSq p a mult (insert e S')
            (Function.update v' e true) U' (s + m * (a1 - ap)) hi) / (2 * c)) +
          (1 - p e) * ((c ^ 2 + ExpTree.supMartingaleSq p a mult (insert e S')
            (Function.update v' e false) U' (s + m * (a0 - ap)) lo) / (2 * c)) =
          (c ^ 2 + (p e * ExpTree.supMartingaleSq p a mult (insert e S')
            (Function.update v' e true) U' (s + m * (a1 - ap)) hi +
            (1 - p e) * ExpTree.supMartingaleSq p a mult (insert e S')
              (Function.update v' e false) U' (s + m * (a0 - ap)) lo)) / (2 * c) := by
        field_simp; ring
      linarith
    | large e tag lo _ ihlo _ =>
      simp only [supMartingaleAbs, ExpTree.supMartingaleSq]
      exact ihlo _ _ _ _
  have h1 := hpt S v U 0 t
  have h2 := ExpTree.supMartingaleSq_le hp a mult hmult S v U 0 t
  simp only [zero_pow two_ne_zero, zero_add] at h2
  exact h1.trans (div_le_div_of_nonneg_right (add_le_add le_rfl h2) (by positivity))

end Percolation.SiteTrigger
