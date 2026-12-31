/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.LevelSet.Basic

/-!
# An expectation that is constant

The conclusion of the level-set argument (`BernoulliCube.LevelSet.Basic`). Let `Z` increase and `W`
decrease, and let `p` be an interior bias at which no change of the bias improves both `E[Z]` and
`E[W]`. See `GUIDE.md`, section 7.

* `exists_levelSetData`: the gradients of `E[Z]` and `E[W]` at `p` are opposite and parallel, so
  the gradient of `E[r Z + W]` vanishes at `p` for some ratio `r > 0`.
* `LevelSetData.eq_zero_of_three_le_card`: a coefficient of `E[r Z + W]` at `p` of order at least
  three vanishes if those of all nonempty proper subsets vanish.
* `LevelSetData.bernExp_eq`: if the coefficients of the pairs that are edges of a connected graph
  are nonpositive, then `E[r Z + W]` is constant.
-/

@[expose] public section

open Finset Filter Topology Function

namespace BernoulliCube

variable {E : Type*} [Fintype E] [DecidableEq E]

namespace LevelSetData

variable {Z W : (E → Bool) → ℝ} {p : E → ℝ} {r : ℝ}

/-- **All coefficients of pairs vanish** if those of the edges of a connected graph are
nonpositive. -/
theorem bernExp_add_single_add_single_eq (hd : LevelSetData Z W p r) (R : E → E → Prop)
    (hconn : ∀ e f, Relation.ReflTransGen R e f)
    (hR : ∀ e f, R e f → e ≠ f →
      bernExp (p + (Pi.single e 1 + Pi.single f 1)) (r • Z + W) ≤ bernExp p (r • Z + W))
    {e f : E} (hef : e ≠ f) :
    bernExp (p + (Pi.single e 1 + Pi.single f 1)) (r • Z + W) = bernExp p (r • Z + W) := by
  have hadj : ∀ a b, R a b → a = b ∨
      bernExp (p + (Pi.single a 1 + Pi.single b 1)) (r • Z + W) = bernExp p (r • Z + W) :=
    fun a b hab => (eq_or_ne a b).imp_right fun hne =>
      le_antisymm (hR a b hab hne) (hd.le_bernExp_add_single_add_single hne)
  have key : ∀ b, Relation.ReflTransGen R e b → e = b ∨
      bernExp (p + (Pi.single e 1 + Pi.single b 1)) (r • Z + W) = bernExp p (r • Z + W) := by
    intro b hb
    induction hb with
    | refl => exact .inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with rfl | h
      · exact hadj _ _ hbc
      by_cases hec : e = c
      · exact .inl hec
      by_cases hbc' : b = c
      · exact .inr (hbc' ▸ h)
      by_cases heb : e = b
      · exact heb ▸ hadj _ _ hbc
      have h' := (hadj b c hbc).resolve_left hbc'
      exact .inr (le_antisymm (hd.bernExp_add_single_add_single_le heb hec hbc' h h')
        (hd.le_bernExp_add_single_add_single hec))
  exact (key f (hconn e f)).resolve_left hef

/-- The sign of a first-order condition along a level curve: `c P (-s / x) ≤ 0` gives
`0 ≤ c (P s)` when `x > 0`. -/
private theorem sign_of_level_curve {c P s x : ℝ} (hx : 0 < x) (h : c * P * (-s / x) ≤ 0) :
    0 ≤ c * (P * s) := by
  by_contra hy
  have h1 : c * P * (-s / x) = -(c * (P * s)) * x⁻¹ := by ring
  have h2 := mul_pos (neg_pos.2 (not_le.1 hy)) (inv_pos.2 hx)
  linarith

/-- **Both signs at order at least three.** If on the vectors supported in `S`, `3 ≤ |S|`, the
increment of `E[r Z + W]` is `c ∏_S Δ`, then `c = 0`: move along level curves on which the
product of the displacements is negative, and on which it is positive. -/
theorem eq_zero_of_three_le_card (hd : LevelSetData Z W p r) {S : Finset E} (hS : 3 ≤ S.card)
    {c : ℝ} (hV : ∀ Δ : E → ℝ, (∀ e ∉ S, Δ e = 0) →
      bernExp (p + Δ) (r • Z + W) - bernExp p (r • Z + W) = c * ∏ e ∈ S, Δ e) :
    c = 0 := by
  obtain ⟨f, hf⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hcard : (S.erase f).card = S.card - 1 := Finset.card_erase_of_mem hf
  obtain ⟨g, hg⟩ : (S.erase f).Nonempty := Finset.card_pos.1 (by omega)
  have hT2 : (2 : ℝ) ≤ ((S.erase f).card : ℝ) := by
    have : 2 ≤ (S.erase f).card := by omega
    exact_mod_cast this
  have hT0 : (0 : ℝ) < ((S.erase f).card : ℝ) := by linarith
  have hx : ∀ i, 0 < influence p Z i := hd.influence_pos
  have hT1 : ∑ i, (if i ∈ S.erase f then (1 : ℝ) else 0) = ((S.erase f).card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- the weight `1 / x` on `S - f`: the coefficient `c` is nonnegative
  have hA : 0 ≤ c := by
    obtain ⟨ξ, hξi⟩ : ∃ ξ : E → ℝ, ∀ i, ξ i =
        if i ∈ S.erase f then 1 / influence p Z i else 0 := ⟨_, fun i => rfl⟩
    have hξsupp : ∀ i ∉ S.erase f, ξ i = 0 := fun i hi => by rw [hξi, ite_eq_right hi]
    have hprod : 0 < ∏ i ∈ S.erase f, ξ i := by
      have h1 : ∏ i ∈ S.erase f, ξ i = ∏ i ∈ S.erase f, 1 / influence p Z i :=
        Finset.prod_congr rfl fun i hi => by rw [hξi, ite_eq_left hi]
      rw [h1]
      exact Finset.prod_pos fun i _ => one_div_pos.2 (hx i)
    have hsum : ∑ i, ξ i * influence p Z i = ((S.erase f).card : ℝ) := by
      have h1 : ∀ i, ξ i * influence p Z i = if i ∈ S.erase f then (1 : ℝ) else 0 :=
        fun i => by
          rw [hξi]
          split_ifs with hi
          · exact one_div_mul_cancel (hx i).ne'
          · simp
      rw [Finset.sum_congr rfl fun i _ => h1 i, hT1]
    have h2 := sign_of_level_curve (hx f) (hd.mul_prod_nonpos_of_eq hf hξsupp hV)
    rw [hsum] at h2
    by_contra hcon
    have := mul_neg_of_neg_of_pos (not_le.1 hcon) (mul_pos hprod hT0)
    linarith
  -- the weight `-1 / x` at `g` and `2 / x` on the rest of `S - f`: `c ≤ 0`
  have hB : c ≤ 0 := by
    obtain ⟨η, hηi⟩ : ∃ η : E → ℝ, ∀ i, η i = if i ∈ S.erase f then
        (if i = g then -1 / influence p Z i else 2 / influence p Z i) else 0 :=
      ⟨_, fun i => rfl⟩
    have hηsupp : ∀ i ∉ S.erase f, η i = 0 := fun i hi => by rw [hηi, ite_eq_right hi]
    have hprod : ∏ i ∈ S.erase f, η i < 0 := by
      rw [← Finset.mul_prod_erase (S.erase f) η hg]
      have hηg : η g = -1 / influence p Z g := by rw [hηi, ite_eq_left hg]; simp
      have hrest : ∏ i ∈ (S.erase f).erase g, η i =
          ∏ i ∈ (S.erase f).erase g, 2 / influence p Z i :=
        Finset.prod_congr rfl fun i hi => by
          obtain ⟨hig, hiT⟩ := Finset.mem_erase.1 hi
          rw [hηi, ite_eq_left hiT, ite_eq_right hig]
      rw [hηg, hrest]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (hx g))
        (Finset.prod_pos fun i _ => div_pos two_pos (hx i))
    have hg1 : ∑ i, (if i = g then (1 : ℝ) else 0) = 1 := by simp
    have hw : ∀ i, η i * influence p Z i =
        2 * (if i ∈ S.erase f then (1 : ℝ) else 0) - 3 * (if i = g then (1 : ℝ) else 0) := by
      intro i
      rw [hηi]
      by_cases hiT : i ∈ S.erase f
      · by_cases hig : i = g
        · simp only [ite_eq_left hiT, ite_eq_left hig]
          rw [div_mul_cancel₀ _ (hx i).ne']
          norm_num
        · simp only [ite_eq_left hiT, ite_eq_right hig]
          rw [div_mul_cancel₀ _ (hx i).ne']
          norm_num
      · have hig : i ≠ g := by
          rintro rfl
          exact hiT hg
        simp only [ite_eq_right hiT, ite_eq_right hig]
        simp
    have hsum : ∑ i, η i * influence p Z i = 2 * ((S.erase f).card : ℝ) - 3 := by
      rw [Finset.sum_congr rfl fun i _ => hw i, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hT1, hg1]
      ring
    have h2 := sign_of_level_curve (hx f) (hd.mul_prod_nonpos_of_eq hf hηsupp hV)
    rw [hsum] at h2
    have hs : (0 : ℝ) < 2 * ((S.erase f).card : ℝ) - 3 := by linarith
    by_contra hcon
    have := mul_neg_of_pos_of_neg (not_le.1 hcon) (mul_neg_of_neg_of_pos hprod hs)
    linarith
  exact le_antisymm hB hA

/-- **All coefficients vanish**, by induction on the support: the increment on the vectors
supported in `S` is `c_S ∏_S Δ`, and `c_S = 0`. -/
theorem bernExp_add_eq_of_support (hd : LevelSetData Z W p r) (R : E → E → Prop)
    (hconn : ∀ e f, Relation.ReflTransGen R e f)
    (hR : ∀ e f, R e f → e ≠ f →
      bernExp (p + (Pi.single e 1 + Pi.single f 1)) (r • Z + W) ≤ bernExp p (r • Z + W))
    (S : Finset E) {Δ : E → ℝ} (hΔ : ∀ e ∉ S, Δ e = 0) :
    bernExp (p + Δ) (r • Z + W) = bernExp p (r • Z + W) := by
  induction S using Finset.strongInduction generalizing Δ with
  | H S ih =>
  set g : (E → ℝ) → ℝ := fun Δ => bernExp (p + Δ) (r • Z + W) - bernExp p (r • Z + W)
  have hmul : ∀ Δ' : E → ℝ, (∀ e ∉ S, Δ' e = 0) →
      g Δ' = g (fun i => if i ∈ S then 1 else 0) * ∏ i ∈ S, Δ' i := fun Δ' hΔ' =>
    eq_mul_prod_of_forall_eq_zero (bernExp_add_sub_update p _)
      (fun Δ'' hΔ'' ⟨i, hi, hΔ''i⟩ => by
        have := ih (S.erase i) (Finset.erase_ssubset hi) (Δ := Δ'') fun k hk => by
          by_cases hki : k = i
          · rwa [hki]
          · exact hΔ'' k fun hkS => hk (Finset.mem_erase.2 ⟨hki, hkS⟩)
        simp only [g, this, sub_self]) hΔ'
  suffices hc : g (fun i => if i ∈ S then 1 else 0) = 0 by
    have := hmul Δ hΔ
    rw [hc, zero_mul] at this
    exact sub_eq_zero.1 this
  rcases Nat.lt_or_ge S.card 3 with hS | hS
  · have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · rw [Finset.card_eq_zero] at h0
      subst h0
      have hind : (fun i => if i ∈ (∅ : Finset E) then (1 : ℝ) else 0) = 0 :=
        funext fun i => by simp
      simp only [g, hind, add_zero, sub_self]
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 h1
      have hind : (fun i => if i ∈ ({e} : Finset E) then (1 : ℝ) else 0) = Pi.single e 1 := by
        funext i
        simp [Pi.single_apply]
      simp only [g, hind, hd.bernExp_add_single, sub_self]
    · obtain ⟨e, f, hef, rfl⟩ := Finset.card_eq_two.1 h2
      have hind : (fun i => if i ∈ ({e, f} : Finset E) then (1 : ℝ) else 0) =
          Pi.single e 1 + Pi.single f 1 := indicator_pair_eq hef
      simp only [g, hind, hd.bernExp_add_single_add_single_eq R hconn hR hef, sub_self]
  · exact hd.eq_zero_of_three_le_card hS hmul

/-- **`E[r Z + W]` is constant** if the coefficients of the pairs that are edges of a connected
graph are nonpositive. -/
theorem bernExp_eq (hd : LevelSetData Z W p r) (R : E → E → Prop)
    (hconn : ∀ e f, Relation.ReflTransGen R e f)
    (hR : ∀ e f, R e f → e ≠ f →
      bernExp (p + (Pi.single e 1 + Pi.single f 1)) (r • Z + W) ≤ bernExp p (r • Z + W))
    (q : E → ℝ) : bernExp q (r • Z + W) = bernExp p (r • Z + W) := by
  have h := hd.bernExp_add_eq_of_support R hconn hR univ (Δ := q - p) (by simp)
  rwa [add_sub_cancel] at h

end LevelSetData

/-- Along a path with derivative `1` at `0`, the value at `0` is exceeded on `𝓝[>] 0`. -/
private theorem eventually_gt_of_hasDerivAt_one {g : ℝ → ℝ} (hg : HasDerivAt g 1 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), g 0 < g s := by
  filter_upwards [hg.tendsto_slope_zero_right.eventually (lt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with s hs hs0
  rw [smul_eq_mul] at hs
  have h := pos_of_mul_pos_right hs (inv_nonneg.2 (Set.mem_Ioi.1 hs0).le)
  rw [zero_add] at h
  linarith

/-- A direction `Δ` with unit increments of both influences yields a bias that improves both
expectations. -/
private theorem exists_bias_improve {E : Type*} [Fintype E] [DecidableEq E]
    {Z W : (E → Bool) → ℝ} {p Δ : E → ℝ}
    (hp : FullSupport p) (hZ : ∑ i, Δ i * influence p Z i = 1)
    (hW : ∑ i, Δ i * influence p W i = 1) :
    ∃ q, IsBias q ∧ bernExp p Z < bernExp q Z ∧ bernExp p W < bernExp q W := by
  have hpath : ∀ i, HasDerivAt (fun s : ℝ => (p + s • Δ) i) (Δ i) 0 := by
    intro i
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Δ i)).const_add (p i)
  have hZd : HasDerivAt (fun s : ℝ => bernExp (p + s • Δ) Z) 1 0 :=
    (hasDerivAt_bernExp (p := fun s : ℝ => p + s • Δ) (p' := Δ) (t := 0) hpath Z).congr_deriv
      (by simpa using hZ)
  have hWd : HasDerivAt (fun s : ℝ => bernExp (p + s • Δ) W) 1 0 :=
    (hasDerivAt_bernExp (p := fun s : ℝ => p + s • Δ) (p' := Δ) (t := 0) hpath W).congr_deriv
      (by simpa using hW)
  have hBd : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, p i + s * Δ i ∈ Set.Ioo (0 : ℝ) 1 := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc : Continuous fun s : ℝ => p i + s * Δ i := by fun_prop
    exact (hc.tendsto' 0 (p i) (by simp)).eventually (Ioo_mem_nhds (hp i).1 (hp i).2)
  have hZe : ∀ᶠ s in 𝓝[>] (0 : ℝ), bernExp p Z < bernExp (p + s • Δ) Z := by
    filter_upwards [eventually_gt_of_hasDerivAt_one hZd] with s hs
    simpa using hs
  have hWe : ∀ᶠ s in 𝓝[>] (0 : ℝ), bernExp p W < bernExp (p + s • Δ) W := by
    filter_upwards [eventually_gt_of_hasDerivAt_one hWd] with s hs
    simpa using hs
  have hBe : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, p i + s * Δ i ∈ Set.Ioo (0 : ℝ) 1 :=
    nhdsWithin_le_nhds hBd
  obtain ⟨s, hZs, hWs, hBs⟩ := (hZe.and (hWe.and hBe)).exists
  refine ⟨p + s • Δ, fun i => ?_, hZs, hWs⟩
  have h := hBs i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo] at h ⊢
  exact ⟨h.1.le, h.2.le⟩

/-- The pairing of a vector supported on `{e, f}` with a function. -/
private theorem sum_single_add_single_mul {E : Type*} [Fintype E] [DecidableEq E]
    {e f : E} (g : E → ℝ) (a b : ℝ) :
    ∑ i, (Pi.single e a + Pi.single f b : E → ℝ) i * g i = a * g e + b * g f := by
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, ite_mul]

/-- **Opposite gradients.** If no bias improves both `E[Z]` and `E[W]` at the interior bias `p`,
then `x_e y_f = x_f y_e` for the influences `x` on `Z` and `y` on `W`: otherwise a move of two
biases improves both. -/
theorem influence_mul_influence_eq {Z W : (E → Bool) → ℝ} {p : E → ℝ} (hp : FullSupport p)
    (hH : ∀ q, IsBias q → bernExp p Z < bernExp q Z → bernExp q W ≤ bernExp p W) (e f : E) :
    influence p Z e * influence p W f = influence p Z f * influence p W e := by
  by_cases hef : e = f
  · subst hef
    rfl
  by_contra hne
  have hD : influence p Z e * influence p W f - influence p Z f * influence p W e ≠ 0 :=
    sub_ne_zero.2 hne
  obtain ⟨q, hq, h₁, h₂⟩ := exists_bias_improve (Z := Z) (W := W) hp
    (Δ := (Pi.single e ((influence p W f - influence p Z f) / (influence p Z e * influence p W f -
      influence p Z f * influence p W e)) + Pi.single f ((influence p Z e - influence p W e) /
      (influence p Z e * influence p W f - influence p Z f * influence p W e)) : E → ℝ))
    (by
      rw [sum_single_add_single_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
        ← add_div, div_eq_one_iff_eq hD]
      ring)
    (by
      rw [sum_single_add_single_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
        ← add_div, div_eq_one_iff_eq hD]
      ring)
  exact absurd (hH q hq h₁) (not_le.2 h₂)

/-- **The ratio.** If no bias improves both `E[Z]` and `E[W]` at the interior bias `p`, `Z`
increases, `W` decreases, every coordinate influences `Z` or `W`, and neither gradient vanishes,
then the hypotheses of the level-set argument hold with some ratio. -/
theorem exists_levelSetData {Z W : (E → Bool) → ℝ} {p : E → ℝ} (hp : FullSupport p)
    (hZ : Monotone Z) (hW : Antitone W)
    (hH : ∀ q, IsBias q → bernExp p Z < bernExp q Z → bernExp q W ≤ bernExp p W)
    (hpos : ∀ e, 0 < influence p Z e - influence p W e) (hZ0 : ∃ e, influence p Z e ≠ 0)
    (hW0 : ∃ e, influence p W e ≠ 0) : ∃ r, LevelSetData Z W p r := by
  have hB : IsBias p := hp.isBias
  have hx : ∀ e, 0 ≤ influence p Z e := fun e => influence_nonneg hB hZ e
  have hyy : ∀ e, 0 ≤ -influence p W e := fun e => by
    rw [← influence_neg]
    exact influence_nonneg hB hW.neg e
  have hmul : ∀ e f, influence p Z e * -influence p W f = influence p Z f * -influence p W e :=
    fun e f => by linear_combination -influence_mul_influence_eq hp hH e f
  obtain ⟨e₀, he₀⟩ := hZ0
  have hxe₀ : 0 < influence p Z e₀ := lt_of_le_of_ne (hx e₀) (Ne.symm he₀)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = -influence p W e₀ / influence p Z e₀ := ⟨_, rfl⟩
  have hlin : ∀ f, -influence p W f = r * influence p Z f := by
    intro f
    rw [hr, div_mul_eq_mul_div, eq_div_iff hxe₀.ne']
    linear_combination hmul e₀ f
  have hr_pos : 0 < r := by
    obtain ⟨f₀, hf₀⟩ := hW0
    have hyf₀ : 0 < -influence p W f₀ :=
      lt_of_le_of_ne (hyy f₀) (fun h => hf₀ (by linarith))
    have h1 : 0 < r * influence p Z f₀ := by
      rw [← hlin f₀]
      exact hyf₀
    by_contra! hcon
    nlinarith [hx f₀]
  have hxpos : ∀ f, 0 < influence p Z f := by
    intro f
    by_contra! hcon
    nlinarith [hx f, hpos f, hlin f]
  exact ⟨r, ⟨hp, hZ, hxpos, hr_pos, fun e => by linarith [hlin e],
    fun q hq hlt => hH q hq hlt⟩⟩

end BernoulliCube
