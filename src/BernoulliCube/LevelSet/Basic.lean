/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.CoordinateAffine
public import BernoulliCube.EssentialCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The level-set argument

Let `Z` and `W` be functions on the cube, let `Z` increase, and let `p` be an interior bias at which
no change of the bias improves both `E[Z]` and `E[W]`. Let the gradient of `E[V]`, `V = r Z + W`,
vanish at `p` (`LevelSetData`; such a ratio `r` exists by `exists_levelSetData` in
`BernoulliCube.LevelSet.Main`). See `GUIDE.md`, section 7.

On the level set of `E[Z]` through `p` the expectation `E[V]` is largest at `p`
(`LevelSetData.bernExp_le_of_eq`). Moving along the level set gives the signs of the coefficients of
`E[V]` at `p`:

* the coefficients of order two are nonnegative
  (`LevelSetData.le_bernExp_add_single_add_single`);
* the one of `{e, g}` is nonpositive if those of `{e, f}` and `{f, g}` vanish
  (`LevelSetData.bernExp_add_single_add_single_le`).

The level curves are found by solving for one coordinate, in which `E[Z]` is affine with a positive
slope (`LevelSetData.exists_levelCurve`); no implicit function theorem is needed.
-/

@[expose] public section

open Finset Filter Topology Function

namespace BernoulliCube

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Hypotheses of the level-set argument for the expectations of `Z` and `W` at the bias `p` with
the ratio `r`: `p` is interior, `Z` increases and every bias has a positive influence on it, the
influences on `W` are `-r` times those on `Z`, and no bias increases `E[Z]` and `E[W]` at once. -/
structure LevelSetData (Z W : (E → Bool) → ℝ) (p : E → ℝ) (r : ℝ) : Prop where
  /-- The bias is interior. -/
  fullSupport : FullSupport p
  /-- `Z` is increasing. -/
  monotone : Monotone Z
  /-- Every coordinate has a positive influence on `Z`. -/
  influence_pos : ∀ e, 0 < influence p Z e
  /-- The ratio is positive. -/
  ratio_pos : 0 < r
  /-- The influences on `W` are `-r` times the influences on `Z`. -/
  influence_eq : ∀ e, influence p W e = -(r * influence p Z e)
  /-- No bias increases both expectations. -/
  le_of_lt : ∀ q, IsBias q → bernExp p Z < bernExp q Z → bernExp q W ≤ bernExp p W

namespace LevelSetData

variable {Z W : (E → Bool) → ℝ} {p : E → ℝ} {r : ℝ}

/-- The influences on `Z` are positive at every interior bias. -/
theorem influence_pos_of_fullSupport (hd : LevelSetData Z W p r) {q : E → ℝ}
    (hq : FullSupport q) (e : E) : 0 < influence q Z e :=
  (influence_pos_iff hq hd.monotone).2
    ((influence_pos_iff hd.fullSupport hd.monotone).1 (hd.influence_pos e))

/-- The gradient of `E[r Z + W]` vanishes at `p`. -/
theorem influence_eq_zero (hd : LevelSetData Z W p r) (e : E) :
    influence p (r • Z + W) e = 0 := by
  have hc : ∀ x, coordDeriv (r • Z + W) e x = r * coordDeriv Z e x + coordDeriv W e x := by
    intro x
    simp only [coordDeriv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsplit : influence p (r • Z + W) e = r * influence p Z e + influence p W e := by
    unfold influence
    rw [bernExp_congr p hc, bernExp_add p (fun x => r * coordDeriv Z e x) (coordDeriv W e),
      bernExp_const_mul]
  rw [hsplit, hd.influence_eq e]
  ring

/-- `E[r Z + W]` does not change along a coordinate line through `p`. -/
theorem bernExp_add_single (hd : LevelSetData Z W p r) (e : E) (t : ℝ) :
    bernExp (p + Pi.single e t) (r • Z + W) = bernExp p (r • Z + W) := by
  have hp : p + Pi.single e t = update p e (p e + t) := by
    funext j
    by_cases hj : j = e <;> simp [hj]
  rw [hp, bernExp_update_bias_eq_add, hd.influence_eq_zero e, mul_zero, add_zero]

/-- The expectation of `r Z + W` splits linearly. -/
private theorem bernExp_smul_add_split (p : E → ℝ) (r : ℝ) (Z W : (E → Bool) → ℝ) :
    bernExp p (r • Z + W) = r * bernExp p Z + bernExp p W := by
  have hf : r • Z + W = fun x => r * Z x + W x := by
    funext x
    simp
  rw [hf, bernExp_add p (fun x => r * Z x) W, bernExp_const_mul]

/-- **The constrained maximum.** On the level set of `E[Z]` through `p`, `E[r Z + W]` is largest
at `p`: otherwise a small increase of one bias would improve both expectations. -/
theorem bernExp_le_of_eq (hd : LevelSetData Z W p r) {q : E → ℝ} (hq : FullSupport q)
    (hz : bernExp q Z = bernExp p Z) : bernExp q (r • Z + W) ≤ bernExp p (r • Z + W) := by
  by_contra hcon
  rw [not_le, bernExp_smul_add_split, bernExp_smul_add_split, hz] at hcon
  have hδ : 0 < bernExp q W - bernExp p W := by linarith
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e⟩⟩
  · obtain rfl : q = p := funext fun i => isEmptyElim i
    exact lt_irrefl _ hcon
  · have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), s < 1 - q e := eventually_lt_nhds (by linarith [(hq e).2])
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), -(bernExp q W - bernExp p W) < s * influence q W e :=
      ((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).eventually_const_lt
        (by linarith)
    obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ : ∃ s : ℝ, (s < 1 - q e ∧
        -(bernExp q W - bernExp p W) < s * influence q W e) ∧ 0 < s :=
      ((eventually_nhdsWithin_of_eventually_nhds (h1.and h2)).and
        (eventually_nhdsWithin_of_forall fun _ hx => hx : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)).exists
    have hbias : IsBias (update q e (q e + s)) :=
      hq.isBias.update e ⟨by linarith [(hq e).1], by linarith⟩
    have hmove : ∀ F : (E → Bool) → ℝ,
        bernExp (update q e (q e + s)) F = bernExp q F + s * influence q F e := fun F => by
      rw [bernExp_update_bias_eq_add]
      ring
    have hlt1 : bernExp p Z < bernExp (update q e (q e + s)) Z := by
      rw [hmove]
      linarith [mul_pos hs0 (hd.influence_pos_of_fullSupport hq e)]
    linarith [hd.le_of_lt _ hbias hlt1, hmove W]

/-- **Level curves.** Move `p` along `ξ` and solve `E[Z] = E[Z](p)` for the coordinate `f`, in
which `E[Z]` is affine with a positive slope. The displacement `τ s` of `f` has the slope
`-(∑ ξ_e x_e) / x_f` at `0`, where `x` are the influences on `Z`, and `E[r Z + W]` is at most its
value at `p` near `0`. -/
theorem exists_levelCurve (hd : LevelSetData Z W p r) (f : E) (ξ : E → ℝ) (hξ : ξ f = 0) :
    ∃ τ : ℝ → ℝ, Tendsto (fun s => τ s / s) (𝓝[≠] 0)
        (𝓝 (-(∑ e, ξ e * influence p Z e) / influence p Z f)) ∧
      ∀ᶠ s in 𝓝 0, bernExp (p + (s • ξ + Pi.single f (τ s))) (r • Z + W) ≤
        bernExp p (r • Z + W) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → ℝ, ∀ s, τ s = (bernExp p Z - bernExp (p + s • ξ) Z) /
      influence (p + s • ξ) Z f := ⟨_, fun s => rfl⟩
  have hpath : Continuous fun s : ℝ => p + s • ξ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hDc : Continuous fun s : ℝ => influence (p + s • ξ) Z f :=
    (continuous_bernExp (coordDeriv Z f)).comp hpath
  have hD0pos : 0 < influence (p + (0 : ℝ) • ξ) Z f := by simpa using hd.influence_pos f
  have hτc : ContinuousAt τ 0 := by
    rw [funext hτ]
    exact (continuousAt_const.sub
      ((continuous_bernExp Z).comp hpath).continuousAt).div hDc.continuousAt hD0pos.ne'
  have hτ0 : τ 0 = 0 := by simp [hτ 0]
  have hT : Tendsto (fun s : ℝ => p + (s • ξ + Pi.single f (τ s))) (𝓝 0) (𝓝 p) := by
    have hcont : ContinuousAt (fun s : ℝ => p + (s • ξ + Pi.single f (τ s))) 0 :=
      continuousAt_const.add ((continuous_id.smul continuous_const).continuousAt.add
        ((continuous_single f).continuousAt.comp hτc))
    simpa [hτ0] using hcont.tendsto
  have hc : ∀ s : ℝ, p + (s • ξ + Pi.single f (τ s)) = update (p + s • ξ) f (p f + τ s) := by
    intro s
    funext j
    by_cases hj : j = f <;> simp [hj, hξ]
  have hopen : IsOpen {q : E → ℝ | FullSupport q} := by
    simp only [FullSupport, Set.ofPred_forall, Set.ofPred_and]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
  have hz : ∀ s : ℝ, 0 < influence (p + s • ξ) Z f →
      bernExp (update (p + s • ξ) f (p f + τ s)) Z = bernExp p Z := by
    intro s hs
    have hf : (p + s • ξ) f = p f := by simp [hξ]
    rw [bernExp_update_bias_eq_add, hf, add_sub_cancel_left, hτ s, div_mul_cancel₀ _ hs.ne']
    ring
  have hlim : Tendsto (fun s : ℝ => τ s / s) (𝓝[≠] 0)
      (𝓝 (-(∑ e, ξ e * influence p Z e) / influence p Z f)) := by
    have h := hasDerivAt_bernExp (p := fun s : ℝ => p + s • ξ) (p' := ξ) (t := 0)
      (fun i => by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (ξ i)).const_add (p i)) Z
    simp only [zero_smul, add_zero] at h
    have hs := h.tendsto_slope_zero
    simp only [zero_add, zero_smul, add_zero] at hs
    have hDl : Tendsto (fun s : ℝ => influence (p + s • ξ) Z f) (𝓝[≠] 0)
        (𝓝 (influence p Z f)) := by
      simpa using (hDc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    refine Tendsto.congr (fun s => ?_) (hs.neg.div hDl (hd.influence_pos f).ne')
    simp only [Pi.div_apply, smul_eq_mul]
    rw [hτ s]
    ring
  refine ⟨τ, hlim, ?_⟩
  filter_upwards [hT.eventually_mem (hopen.mem_nhds hd.fullSupport),
    (hDc.tendsto 0).eventually (lt_mem_nhds hD0pos)] with s hs h2
  rw [hc s]
  exact hd.bernExp_le_of_eq (by rw [← hc s]; exact hs) (hz s h2)

omit [Fintype E] in
/-- Helper: the product of a level-curve increment over `S - f`. -/
private theorem prod_levelCurve_erase {S : Finset E} {f : E} (ξ : E → ℝ) (s t : ℝ) :
    ∏ e ∈ S.erase f, (s • ξ + (Pi.single f t : E → ℝ)) e =
      s ^ (S.erase f).card * ∏ e ∈ S.erase f, ξ e := by
  have h : ∀ e ∈ S.erase f, (s • ξ + (Pi.single f t : E → ℝ)) e = s * ξ e := fun e he => by
    simp [ne_of_mem_erase he]
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_const]

omit [Fintype E] in
/-- Helper: the product of a level-curve increment over `S`. -/
private theorem prod_levelCurve {S : Finset E} {f : E} (hf : f ∈ S) {ξ : E → ℝ}
    (hξf : ξ f = 0) (s t : ℝ) :
    ∏ e ∈ S, (s • ξ + (Pi.single f t : E → ℝ)) e =
      t * (s ^ (S.erase f).card * ∏ e ∈ S.erase f, ξ e) := by
  have hfv : (s • ξ + (Pi.single f t : E → ℝ)) f = t := by simp [hξf]
  rw [← Finset.mul_prod_erase S _ hf, hfv, prod_levelCurve_erase]

/-- **First order along a level curve.** If on the vectors supported in `S` the increment of
`E[r Z + W]` is `c ∏_S Δ + d ∏_{S - f} Δ`, then `d ∏_{S - f} ξ ≤ 0` for every `ξ` supported in
`S - f`. -/
theorem mul_prod_nonpos_of_eq_add (hd : LevelSetData Z W p r) {S : Finset E} {f : E} (hf : f ∈ S)
    {ξ : E → ℝ} (hξ : ∀ e ∉ S.erase f, ξ e = 0) {c d : ℝ}
    (hV : ∀ Δ : E → ℝ, (∀ e ∉ S, Δ e = 0) →
      bernExp (p + Δ) (r • Z + W) - bernExp p (r • Z + W) =
        c * ∏ e ∈ S, Δ e + d * ∏ e ∈ S.erase f, Δ e) :
    d * ∏ e ∈ S.erase f, ξ e ≤ 0 := by
  have hξf : ξ f = 0 := hξ f (by simp)
  obtain ⟨τ, hτL, hτV⟩ := hd.exists_levelCurve f ξ hξf
  have hsupp : ∀ s : ℝ, ∀ e ∉ S, (s • ξ + (Pi.single f (τ s) : E → ℝ)) e = 0 := fun s e he => by
    have hef : e ≠ f := fun h => he (by rw [h]; exact hf)
    simp [hef, hξ e (fun h => he (Finset.mem_of_mem_erase h))]
  have hV' : ∀ s : ℝ, bernExp (p + (s • ξ + Pi.single f (τ s))) (r • Z + W) -
      bernExp p (r • Z + W) =
        s ^ (S.erase f).card * ((∏ e ∈ S.erase f, ξ e) * (c * τ s + d)) := fun s => by
    rw [hV _ (hsupp s), prod_levelCurve hf hξf, prod_levelCurve_erase]
    ring
  have hle : ∀ᶠ s in 𝓝 (0 : ℝ),
      s ^ (S.erase f).card * ((∏ e ∈ S.erase f, ξ e) * (c * τ s + d)) ≤ 0 := by
    filter_upwards [hτV] with s hs
    rw [← hV' s]
    exact sub_nonpos.2 hs
  have hlePos : ∀ᶠ s in 𝓝[>] (0 : ℝ), (∏ e ∈ S.erase f, ξ e) * (c * τ s + d) ≤ 0 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hle, eventually_mem_nhdsWithin]
      with s hs hs0
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact hs) (pow_pos hs0 _)
  have hτ0 : Tendsto τ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 := hid.mul (hτL.mono_left (nhdsGT_le_nhdsNE 0))
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    have hne : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'
    change s * (τ s / s) = τ s
    field_simp
  calc d * ∏ e ∈ S.erase f, ξ e = (∏ e ∈ S.erase f, ξ e) * (c * 0 + d) := by ring
    _ ≤ 0 := le_of_tendsto (((hτ0.const_mul c).add_const d).const_mul _) hlePos

/-- **Second order along a level curve.** If on the vectors supported in `S` the increment of
`E[r Z + W]` is `c ∏_S Δ`, then `c ∏_S ξ ≤ 0` for every `ξ` supported in `S - f`, completed at `f`
by `ξ_f = -(∑ ξ_e x_e) / x_f`. -/
theorem mul_prod_nonpos_of_eq (hd : LevelSetData Z W p r) {S : Finset E} {f : E} (hf : f ∈ S)
    {ξ : E → ℝ} (hξ : ∀ e ∉ S.erase f, ξ e = 0) {c : ℝ}
    (hV : ∀ Δ : E → ℝ, (∀ e ∉ S, Δ e = 0) →
      bernExp (p + Δ) (r • Z + W) - bernExp p (r • Z + W) = c * ∏ e ∈ S, Δ e) :
    c * (∏ e ∈ S.erase f, ξ e) * (-(∑ e, ξ e * influence p Z e) / influence p Z f) ≤ 0 := by
  have hξf : ξ f = 0 := hξ f (by simp)
  obtain ⟨τ, hτL, hτV⟩ := hd.exists_levelCurve f ξ hξf
  have hsupp : ∀ s : ℝ, ∀ e ∉ S, (s • ξ + (Pi.single f (τ s) : E → ℝ)) e = 0 := fun s e he => by
    have hef : e ≠ f := fun h => he (by rw [h]; exact hf)
    simp [hef, hξ e (fun h => he (Finset.mem_of_mem_erase h))]
  have hV' : ∀ s : ℝ, bernExp (p + (s • ξ + Pi.single f (τ s))) (r • Z + W) -
      bernExp p (r • Z + W) =
        c * (τ s * (s ^ (S.erase f).card * ∏ e ∈ S.erase f, ξ e)) := fun s => by
    rw [hV _ (hsupp s), prod_levelCurve hf hξf]
  have hle : ∀ᶠ s in 𝓝 (0 : ℝ),
      c * (τ s * (s ^ (S.erase f).card * ∏ e ∈ S.erase f, ξ e)) ≤ 0 := by
    filter_upwards [hτV] with s hs
    rw [← hV' s]
    exact sub_nonpos.2 hs
  have hlePos : ∀ᶠ s in 𝓝[>] (0 : ℝ), c * (∏ e ∈ S.erase f, ξ e) * (τ s / s) ≤ 0 := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hle, eventually_mem_nhdsWithin]
      with s hs hs0
    have hne : s ≠ 0 := (Set.mem_Ioi.mp hs0).ne'
    have hsτ : s * (τ s / s) = τ s := by field_simp
    have e : c * (τ s * (s ^ (S.erase f).card * ∏ e ∈ S.erase f, ξ e)) =
        (s ^ (S.erase f).card * s) * (c * (∏ e ∈ S.erase f, ξ e) * (τ s / s)) := by
      linear_combination (-(c * s ^ (S.erase f).card * ∏ e ∈ S.erase f, ξ e)) * hsτ
    exact le_of_mul_le_mul_left (by rw [mul_zero, ← e]; exact hs)
      (mul_pos (pow_pos (Set.mem_Ioi.mp hs0) _) (Set.mem_Ioi.mp hs0))
  exact le_of_tendsto ((hτL.mono_left (nhdsGT_le_nhdsNE 0)).const_mul _) hlePos

/-- **The expansion in two coordinates.** Since the gradient vanishes, `E[r Z + W]` changes by
`c s t` when the biases of `e` and `f` change by `s` and `t`. -/
theorem bernExp_add_single_add_single (hd : LevelSetData Z W p r) {e f : E} (hef : e ≠ f)
    (s t : ℝ) :
    bernExp (p + (Pi.single e s + Pi.single f t)) (r • Z + W) = bernExp p (r • Z + W) +
      (bernExp (p + (Pi.single e 1 + Pi.single f 1)) (r • Z + W) - bernExp p (r • Z + W)) *
        (s * t) := by
  have hsupp : ∀ (a b : ℝ), ∀ k ∉ ({e, f} : Finset E),
      (Pi.single e a + Pi.single f b : E → ℝ) k = 0 := fun a b k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]
  have key := eq_mul_prod_of_forall_eq_zero
    (g := fun Δ => bernExp (p + Δ) (r • Z + W) - bernExp p (r • Z + W))
    (bernExp_add_sub_update p _) (S := {e, f}) (fun Δ hΔ ⟨i, hi, hΔi⟩ => by
      rw [eq_single_add_single_of_support hef hΔ]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hΔi, Pi.single_zero, zero_add, hd.bernExp_add_single, sub_self]
      · rw [Finset.mem_singleton.1 hi] at hΔi
        rw [hΔi, Pi.single_zero, add_zero, hd.bernExp_add_single, sub_self])
    (hsupp s t)
  have hind : (fun i => if i ∈ ({e, f} : Finset E) then (1 : ℝ) else 0) =
      Pi.single e 1 + Pi.single f 1 := indicator_pair_eq hef
  have hprod : ∏ i ∈ ({e, f} : Finset E), (Pi.single e s + Pi.single f t : E → ℝ) i = s * t := by
    rw [Finset.prod_pair hef]
    simp [hef, hef.symm]
  simp only [hind, hprod] at key
  linarith

/-- **The coefficients of the pairs are nonnegative**: move along `ξ = (x_f, -x_e)`. -/
theorem le_bernExp_add_single_add_single (hd : LevelSetData Z W p r) {e f : E} (hef : e ≠ f) :
    bernExp p (r • Z + W) ≤ bernExp (p + (Pi.single e 1 + Pi.single f 1)) (r • Z + W) := by
  set c := bernExp (p + (Pi.single e 1 + Pi.single f 1)) (r • Z + W) - bernExp p (r • Z + W)
  have hV : ∀ Δ : E → ℝ, (∀ k ∉ ({e, f} : Finset E), Δ k = 0) →
      bernExp (p + Δ) (r • Z + W) - bernExp p (r • Z + W) = c * ∏ k ∈ {e, f}, Δ k := by
    intro Δ hΔ
    rw [Finset.prod_pair hef]
    conv_lhs => rw [eq_single_add_single_of_support hef hΔ]
    rw [hd.bernExp_add_single_add_single hef]
    ring
  have herase : ({e, f} : Finset E).erase f = {e} := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, rfl | rfl⟩
      · rfl
      · exact absurd rfl hk
    · rintro rfl
      exact ⟨hef, .inl rfl⟩
  have h := hd.mul_prod_nonpos_of_eq (S := {e, f}) (f := f) (by simp) (ξ := Pi.single e 1)
    (fun k hk => by
      rw [herase, Finset.mem_singleton] at hk
      simp [hk]) hV
  rw [herase, Finset.prod_singleton, Pi.single_eq_same, mul_one] at h
  have hsum : ∑ k, (Pi.single e (1 : ℝ) : E → ℝ) k * influence p Z k = influence p Z e := by
    simp [Pi.single_apply]
  rw [hsum] at h
  have hxe := hd.influence_pos e
  have hxf := hd.influence_pos f
  have hneg : -influence p Z e / influence p Z f < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.2 hxe) hxf
  have : 0 ≤ c := by
    by_contra hc
    exact (not_lt.2 h) (mul_pos_of_neg_of_neg (not_le.1 hc) hneg)
  linarith

omit [Fintype E] in
/-- Along one coordinate, the product of two coordinates is affine. -/
private theorem update_mul_update_affine {e g : E} (heg : e ≠ g) (Δ : E → ℝ) (i : E) (s : ℝ) :
    update Δ i s e * update Δ i s g = update Δ i 0 e * update Δ i 0 g +
      s * (update Δ i 1 e * update Δ i 1 g - update Δ i 0 e * update Δ i 0 g) := by
  by_cases hie : i = e
  · simp [hie, heg.symm]
  · by_cases hig : i = g
    · simp [hig, heg, mul_comm]
    · simp [Ne.symm hie, Ne.symm hig]

omit [Fintype E] in
/-- A vector vanishing off `S` and at `a` vanishes off `S - a`. -/
private theorem zero_off_of_erase {Δ : E → ℝ} {S T : Finset E} {a : E} (hΔ : ∀ k ∉ S, Δ k = 0)
    (ha : Δ a = 0) (hT : S.erase a = T) : ∀ k ∉ T, Δ k = 0 := by
  subst hT
  intro k hk
  by_cases hka : k = a
  · rw [hka]
    exact ha
  · exact hΔ k fun hkS => hk (Finset.mem_erase.2 ⟨hka, hkS⟩)

/-- On the vectors supported in a pair `{a, b}`, the increment is the coefficient of the pair
times `Δ a * Δ b`. -/
private theorem pair_increment (hd : LevelSetData Z W p r) {a b : E} (hab : a ≠ b) {Δ : E → ℝ}
    (hΔ : ∀ k ∉ ({a, b} : Finset E), Δ k = 0) :
    bernExp (p + Δ) (r • Z + W) - bernExp p (r • Z + W) =
      (bernExp (p + (Pi.single a 1 + Pi.single b 1)) (r • Z + W) - bernExp p (r • Z + W)) *
        (Δ a * Δ b) := by
  conv_lhs => rw [eq_single_add_single_of_support hab hΔ]
  rw [hd.bernExp_add_single_add_single hab (Δ a) (Δ b)]
  ring

/-- **Chains of pairs.** If the coefficients of `{e, f}` and `{f, g}` vanish, then the coefficient
of `{e, g}` is nonpositive: move along `(1 / x_e, -2 / x_f, 1 / x_g)`. -/
theorem bernExp_add_single_add_single_le (hd : LevelSetData Z W p r) {e f g : E} (hef : e ≠ f)
    (heg : e ≠ g) (hfg : f ≠ g)
    (h₁ : bernExp (p + (Pi.single e 1 + Pi.single f 1)) (r • Z + W) = bernExp p (r • Z + W))
    (h₂ : bernExp (p + (Pi.single f 1 + Pi.single g 1)) (r • Z + W) = bernExp p (r • Z + W)) :
    bernExp (p + (Pi.single e 1 + Pi.single g 1)) (r • Z + W) ≤ bernExp p (r • Z + W) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = bernExp (p + (Pi.single e 1 + Pi.single g 1)) (r • Z + W) -
      bernExp p (r • Z + W) := ⟨_, rfl⟩
  -- the defect `E[Δ] - c Δ_e Δ_g` is affine in each coordinate
  have hG : ∀ (Δ : E → ℝ) (i : E) (t : ℝ),
      bernExp (p + update Δ i t) (r • Z + W) - bernExp p (r • Z + W) -
          c * (update Δ i t e * update Δ i t g) =
        (bernExp (p + update Δ i 0) (r • Z + W) - bernExp p (r • Z + W) -
            c * (update Δ i 0 e * update Δ i 0 g)) +
          t * ((bernExp (p + update Δ i 1) (r • Z + W) - bernExp p (r • Z + W) -
              c * (update Δ i 1 e * update Δ i 1 g)) -
            (bernExp (p + update Δ i 0) (r • Z + W) - bernExp p (r • Z + W) -
              c * (update Δ i 0 e * update Δ i 0 g))) := by
    intro Δ i t
    rw [bernExp_add_sub_update p (r • Z + W) Δ i t, update_mul_update_affine heg Δ i t]
    ring
  have herase : ({e, f, g} : Finset E).erase f = {e, g} := by
    rw [Finset.erase_insert_of_ne hef, Finset.erase_insert (by simp [hfg])]
  have hgerase : ({e, f, g} : Finset E).erase g = {e, f} := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hkg, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hkg
    · rintro (rfl | rfl)
      · exact ⟨heg, Or.inl rfl⟩
      · exact ⟨hfg, Or.inr (Or.inl rfl)⟩
  -- the defect vanishes when a coordinate of `{e, f, g}` is zero
  have hzero : ∀ Δ : E → ℝ, (∀ i ∉ ({e, f, g} : Finset E), Δ i = 0) →
      (∃ i ∈ ({e, f, g} : Finset E), Δ i = 0) →
      bernExp (p + Δ) (r • Z + W) - bernExp p (r • Z + W) - c * (Δ e * Δ g) = 0 := by
    intro Δ hΔ ⟨i, hi, hΔi⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hie | hif | hig
    · rw [hie] at hΔi
      have hk : ∀ k ∉ ({f, g} : Finset E), Δ k = 0 :=
        zero_off_of_erase hΔ hΔi (Finset.erase_insert (by simp [hef, heg]))
      rw [pair_increment hd hfg hk, h₂, hΔi]
      ring
    · rw [hif] at hΔi
      rw [pair_increment hd heg (zero_off_of_erase hΔ hΔi herase), ← hc, sub_self]
    · rw [hig] at hΔi
      rw [pair_increment hd hef (zero_off_of_erase hΔ hΔi hgerase), h₁, hΔi]
      ring
  -- the expansion on the vectors supported in `{e, f, g}`
  have hex : ∃ c₃ : ℝ, ∀ Δ : E → ℝ, (∀ k ∉ ({e, f, g} : Finset E), Δ k = 0) →
      bernExp (p + Δ) (r • Z + W) - bernExp p (r • Z + W) - c * (Δ e * Δ g) =
        c₃ * ∏ k ∈ ({e, f, g} : Finset E), Δ k :=
    ⟨_, fun Δ hΔ => eq_mul_prod_of_forall_eq_zero
      (g := fun Δ => bernExp (p + Δ) (r • Z + W) - bernExp p (r • Z + W) - c * (Δ e * Δ g))
      hG hzero hΔ⟩
  obtain ⟨c₃, hc₃⟩ := hex
  have hV : ∀ Δ : E → ℝ, (∀ k ∉ ({e, f, g} : Finset E), Δ k = 0) →
      bernExp (p + Δ) (r • Z + W) - bernExp p (r • Z + W) =
        c₃ * ∏ k ∈ ({e, f, g} : Finset E), Δ k + c * ∏ k ∈ ({e, f, g} : Finset E).erase f, Δ k := by
    intro Δ hΔ
    rw [herase, Finset.prod_pair heg]
    linarith [hc₃ Δ hΔ]
  have hf : f ∈ ({e, f, g} : Finset E) := by simp
  have hξsupp : ∀ k ∉ ({e, f, g} : Finset E).erase f,
      (Pi.single e (1 / influence p Z e) + Pi.single g (1 / influence p Z g) : E → ℝ) k = 0 := by
    intro k hk
    rw [herase] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]
  have h := hd.mul_prod_nonpos_of_eq_add hf hξsupp hV
  rw [herase, Finset.prod_pair heg] at h
  have hξe : (Pi.single e (1 / influence p Z e) + Pi.single g (1 / influence p Z g) : E → ℝ) e =
      1 / influence p Z e := by
    simp [heg]
  have hξg : (Pi.single e (1 / influence p Z e) + Pi.single g (1 / influence p Z g) : E → ℝ) g =
      1 / influence p Z g := by
    simp [heg.symm]
  rw [hξe, hξg] at h
  have hpos : 0 < 1 / influence p Z e * (1 / influence p Z g) :=
    mul_pos (one_div_pos.2 (hd.influence_pos e)) (one_div_pos.2 (hd.influence_pos g))
  have hc0 : c ≤ 0 := le_of_mul_le_mul_right (by rw [zero_mul]; exact h) hpos
  linarith

end LevelSetData

end BernoulliCube
