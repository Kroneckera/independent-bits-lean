/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Laws.Patterns
public import PosetLaws.Tools.Probability.Mediator

/-!
# Bands of the double diamond: how well increasing functions separate them

Let `f` be an increasing map of independent bits into the double diamond. The *band* `i` is the
event that `f` is `lower i` or `upper i`. On the band let `L` be the nearest increasing function of
the indicator of `lower i`: it says how well increasing functions separate the outcomes with
`lower i` from those with `upper i`, perfectly where `L` is `0` or `1`, and badly between. In Lean
`L` is the part on the band of one projection of the whole cube (`bandLevel`), with the data `-1`
below the band and `2` above it.

* `bandInt p f i φ` is the integral of `φ(L)` over the band. On each level the share of `lower i` is
  the value of `L` (`bernExp_lower_eq_bandInt`, `bernExp_upper_eq_bandInt`).
* **The price of a level** (`bandInt_price_bot`, `bandInt_price_top`): bad separation is paid by the
  bottom and by the top. For an up-set `U` that meets the band in `upper i` and `c = 1 - P(U)`,
  `E[L (c - L)₊; band] ≤ P(U) P(bot)` and `E[(1 - L) (L - c)₊; band] ≤ (1 - P(U)) P(top)`. The proof
  tests the projection with a mediator of `U`.
* **The cut** (`bandInt_cut`): Harris' inequality for two decreasing functions, one of the levels of
  each band, bounds how well both bands can be separated.

Source: *Monotone Functions of Independent Bits*, the section on the double diamond with two
dependent pairs.
-/

@[expose] public section

namespace PosetLaws.Laws

open Finset BernoulliCube PosetLaws.Tools

/-! ### The data and the levels -/

/-- The part of the double diamond to which a point belongs: `0` below the band `i`, `1` in the
band, `2` above it. -/
def bandPart (i : Bool) : DoubleDiamond → ℕ
  | .bot => 0
  | .lower j => if j = i then 1 else 0
  | .upper j => if j = i then 1 else 2
  | .top => 2

/-- `bandPart` is increasing. -/
theorem monotone_bandPart (i : Bool) : Monotone (bandPart i) := by
  have : ∀ i : Bool, ∀ v w : DoubleDiamond, v ≤ w → bandPart i v ≤ bandPart i w := by decide
  exact this i

/-- The data of the band `i`: `-1` below the band, the indicator of `lower i` on the band, and `2`
above it. -/
def bandData (i : Bool) : DoubleDiamond → ℝ
  | .bot => -1
  | .lower j => if j = i then 1 else -1
  | .upper j => if j = i then 0 else 2
  | .top => 2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ} {f : (ι → Bool) → DoubleDiamond}

/-- The nearest increasing function of the data of the band `i`. -/
noncomputable def bandLevel (p : ι → ℝ) (f : (ι → Bool) → DoubleDiamond) (i : Bool) :
    (ι → Bool) → ℝ :=
  isoProj p fun x => bandData i (f x)

/-- The levels are `-1` below the band, lie in `[0, 1]` on the band, and are `2` above it. -/
theorem bandLevel_eq (hp : FullSupport p) (hf : Monotone f) (i : Bool) (x : ι → Bool) :
    bandLevel p f i x = if bandPart i (f x) = 0 then -1 else if bandPart i (f x) = 1 then
      max 0 (min 1 (bandLevel p f i x)) else 2 := by
  refine congrFun (isoProj_eq_of_sq_sub_le hp (w := fun x => if bandPart i (f x) = 0 then -1 else
    if bandPart i (f x) = 1 then max 0 (min 1 (bandLevel p f i x)) else 2) ?_ fun x => ?_) x
  · intro x y hxy
    have h1 := monotone_bandPart i (hf hxy)
    have h2 : max 0 (min 1 (bandLevel p f i x)) ≤ max 0 (min 1 (bandLevel p f i y)) :=
      max_le_max le_rfl (min_le_min le_rfl (monotone_isoProj hp _ hxy))
    have h3 : ∀ z, max 0 (min 1 (bandLevel p f i z)) ∈ Set.Icc (0 : ℝ) 1 := fun z =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    dsimp only
    split_ifs <;> first | omega | linarith [(h3 x).1, (h3 x).2, (h3 y).1, (h3 y).2]
  · change _ ≤ (_ - bandLevel p f i x) ^ 2
    generalize bandLevel p f i x = t
    have key : ∀ d : ℝ, d ∈ Set.Icc (0 : ℝ) 1 →
        (d - max 0 (min 1 t)) ^ 2 ≤ (d - t) ^ 2 := fun d hd => by
      rcases le_total t 0 with h | h
      · rw [max_eq_left ((min_le_right _ _).trans h)]
        nlinarith [hd.1]
      · rcases le_total t 1 with h' | h'
        · rw [min_eq_right h', max_eq_right h]
        · rw [min_eq_left h', max_eq_right zero_le_one]
          nlinarith [hd.2]
    rcases f x with _ | j | j | _
    · simpa [bandPart, bandData] using sq_nonneg (-1 - t)
    · by_cases h : j = i
      · simpa [bandPart, bandData, h] using key 1 ⟨zero_le_one, le_rfl⟩
      · simpa [bandPart, bandData, h] using sq_nonneg (-1 - t)
    · by_cases h : j = i
      · simpa [bandPart, bandData, h] using key 0 ⟨le_rfl, zero_le_one⟩
      · simpa [bandPart, bandData, h] using sq_nonneg (2 - t)
    · simpa [bandPart, bandData] using sq_nonneg (2 - t)

/-- On the band the levels lie in `[0, 1]`. -/
theorem bandLevel_mem_Icc (hp : FullSupport p) (hf : Monotone f) {i : Bool} {x : ι → Bool}
    (h : bandPart i (f x) = 1) : bandLevel p f i x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bandLevel_eq hp hf, h]
  simp

/-- Outside the band the levels do not lie in `[0, 1]`. -/
theorem bandLevel_notMem_Icc (hp : FullSupport p) (hf : Monotone f) {i : Bool} {x : ι → Bool}
    (h : bandPart i (f x) ≠ 1) : bandLevel p f i x ∉ Set.Icc (0 : ℝ) 1 := by
  rw [bandLevel_eq hp hf]
  split_ifs <;> norm_num

/-- The levels are increasing. -/
theorem monotone_bandLevel (hp : FullSupport p) (f : (ι → Bool) → DoubleDiamond) (i : Bool) :
    Monotone (bandLevel p f i) :=
  monotone_isoProj hp _

/-! ### Integrals over the levels -/

/-- The integral of `φ(L)` over the band `i`. -/
noncomputable def bandInt (p : ι → ℝ) (f : (ι → Bool) → DoubleDiamond) (i : Bool) :
    (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun φ := bernExp p fun x => if bandPart i (f x) = 1 then φ (bandLevel p f i x) else 0
  map_add' φ ψ := by
    rw [← bernExp_add]
    exact bernExp_congr p fun x => by split_ifs <;> simp
  map_smul' c φ := by
    rw [RingHom.id_apply, smul_eq_mul, ← bernExp_const_mul]
    exact bernExp_congr p fun x => by split_ifs <;> simp

/-- Unfolding of `bandInt`. -/
theorem bandInt_apply (p : ι → ℝ) (f : (ι → Bool) → DoubleDiamond) (i : Bool) (φ : ℝ → ℝ) :
    bandInt p f i φ =
      bernExp p fun x => if bandPart i (f x) = 1 then φ (bandLevel p f i x) else 0 :=
  rfl

/-- The integral over a band is a positive functional on the functions on `[0, 1]`. -/
theorem bandInt_nonneg (hp : FullSupport p) (hf : Monotone f) (i : Bool) {φ : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ t) : 0 ≤ bandInt p f i φ := by
  refine bernExp_nonneg hp.isBias fun x => ?_
  split_ifs with h
  exacts [hφ _ (bandLevel_mem_Icc hp hf h), le_rfl]

/-- The integral over a band is increasing. -/
theorem bandInt_mono (hp : FullSupport p) (hf : Monotone f) (i : Bool) {φ ψ : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≤ ψ t) : bandInt p f i φ ≤ bandInt p f i ψ := by
  have := bandInt_nonneg hp hf i (φ := ψ - φ) fun t ht => sub_nonneg.2 (h t ht)
  rw [map_sub] at this
  linarith

/-- **On a level the share of `lower i` is the value of `L`**, in integrated form. -/
theorem bernExp_lower_eq_bandInt (hp : FullSupport p) (hf : Monotone f) (i : Bool) (φ : ℝ → ℝ) :
    bernExp p (fun x => if f x = .lower i then φ (bandLevel p f i x) else 0) =
      bandInt p f i fun t => t * φ t := by
  classical
  have h := bernExp_sub_isoProj_mul_comp hp (fun x => bandData i (f x))
    ((Set.Icc (0 : ℝ) 1).indicator φ)
  rw [bandInt_apply, ← sub_eq_zero, ← bernExp_sub, ← h]
  refine bernExp_congr p fun x => ?_
  change _ = (bandData i (f x) - bandLevel p f i x) *
    (Set.Icc (0 : ℝ) 1).indicator φ (bandLevel p f i x)
  by_cases hx : bandPart i (f x) = 1
  · rw [Set.indicator_of_mem (bandLevel_mem_Icc hp hf hx), ite_eq_left hx]
    rcases hfx : f x with _ | j | j | _ <;> rw [hfx] at hx <;> simp only [bandPart] at hx <;>
      simp_all [bandData]
    ring
  · rw [Set.indicator_of_notMem (bandLevel_notMem_Icc hp hf hx), ite_eq_right hx, ite_eq_right]
    · simp
    · intro h
      simp [h, bandPart] at hx

/-- On a level the share of `upper i` is one minus the value of `L`, in integrated form. -/
theorem bernExp_upper_eq_bandInt (hp : FullSupport p) (hf : Monotone f) (i : Bool) (φ : ℝ → ℝ) :
    bernExp p (fun x => if f x = .upper i then φ (bandLevel p f i x) else 0) =
      bandInt p f i fun t => (1 - t) * φ t := by
  have h1 : (fun t => (1 - t) * φ t) = φ - fun t => t * φ t := by
    ext t
    simp only [Pi.sub_apply]
    ring
  rw [h1, map_sub, ← bernExp_lower_eq_bandInt hp hf, bandInt_apply, ← bernExp_sub]
  refine bernExp_congr p fun x => ?_
  rcases f x with _ | j | j | _
  · simp [bandPart]
  · by_cases h : j = i <;> simp [bandPart, h]
  · by_cases h : j = i <;> simp [bandPart, h]
  · simp [bandPart]

/-- The probability of an event of the law, as an expectation. -/
private theorem bernProb_preimage (p : ι → ℝ) (f : (ι → Bool) → DoubleDiamond)
    (A : Set DoubleDiamond) [DecidablePred (· ∈ A)] :
    bernProb p (f ⁻¹' A) = bernExp p fun x => if f x ∈ A then 1 else 0 :=
  (bernExp_ite_one p _).symm

/-! ### The price of a level -/

section Price

variable {i : Bool} {U : Set DoubleDiamond}

/-- The integral of a mediator over the levels of the band is that of `upper i`. -/
private theorem bernExp_mediator_eq (hp : FullSupport p) (hf : Monotone f)
    (hUl : .lower i ∉ U) (hUu : .upper i ∈ U) {κ : (ι → Bool) → ℝ}
    (hκ : IsMediator p (bandLevel p f i) (f ⁻¹' U) κ) (φ : ℝ → ℝ) :
    bernExp p (fun x => (if bandPart i (f x) = 1 then φ (bandLevel p f i x) else 0) * κ x) =
      bandInt p f i fun t => (1 - t) * φ t := by
  classical
  have h := hκ.bernExp_comp_mul_eq ((Set.Icc (0 : ℝ) 1).indicator φ)
  have e : ∀ x, (if bandPart i (f x) = 1 then φ (bandLevel p f i x) else 0) =
      (Set.Icc (0 : ℝ) 1).indicator φ (bandLevel p f i x) := fun x => by
    by_cases hx : bandPart i (f x) = 1
    · rw [Set.indicator_of_mem (bandLevel_mem_Icc hp hf hx), ite_eq_left hx]
    · rw [Set.indicator_of_notMem (bandLevel_notMem_Icc hp hf hx), ite_eq_right hx]
  simp only [e]
  rw [h, ← bernExp_upper_eq_bandInt hp hf]
  refine bernExp_congr p fun x => ?_
  rw [← e]
  rcases hfx : f x with _ | j | j | _
  · simp [bandPart]
  · by_cases hj : j = i <;> simp [bandPart, hj, hfx, hUl]
  · by_cases hj : j = i <;> simp [bandPart, hj, hfx, hUu]
  · simp [bandPart]

/-- **The test.** On the part of the band where `φ(L) > 0` the mediator is not smaller, in the mean,
on `lower i` than on the whole band. -/
private theorem bandInt_le_bernExp_mediator (hp : FullSupport p) (hf : Monotone f)
    (hUl : .lower i ∉ U) (hUu : .upper i ∈ U) {κ : (ι → Bool) → ℝ}
    (hκ : IsMediator p (bandLevel p f i) (f ⁻¹' U) κ) {φ : ℝ → ℝ} (hφ : ∀ t, 0 ≤ φ t) :
    bandInt p f i (fun t => t * (1 - t) * φ t) ≤
      bernExp p fun x => if f x = .lower i then φ (bandLevel p f i x) * κ x else 0 := by
  classical
  have h := bernExp_sub_isoProj_mul_le_of_levels hp (fun x => bandData i (f x))
    (v := fun x => (Set.Icc (0 : ℝ) 1).indicator φ (bandLevel p f i x) * -κ x) fun x y hxy he => by
      change bandLevel p f i x = bandLevel p f i y at he
      rw [he]
      exact mul_le_mul_of_nonneg_left (neg_le_neg (hκ.le_of_eq x y hxy he))
        (Set.indicator_nonneg (fun t _ => hφ t) _)
  have h1 := bernExp_mediator_eq hp hf hUl hUu hκ fun t => t * φ t
  have e1 : (fun t => (1 - t) * (t * φ t)) = fun t => t * (1 - t) * φ t := by
    ext t
    ring
  rw [e1] at h1
  rw [← h1, ← sub_nonpos, ← bernExp_sub]
  refine le_of_eq_of_le (bernExp_congr p fun x => ?_) h
  change _ = (bandData i (f x) - bandLevel p f i x) *
    ((Set.Icc (0 : ℝ) 1).indicator φ (bandLevel p f i x) * -κ x)
  by_cases hx : bandPart i (f x) = 1
  · rw [Set.indicator_of_mem (bandLevel_mem_Icc hp hf hx), ite_eq_left hx]
    rcases hfx : f x with _ | j | j | _ <;> rw [hfx] at hx <;> simp only [bandPart] at hx <;>
      simp_all [bandData] <;> ring
  · rw [Set.indicator_of_notMem (bandLevel_notMem_Icc hp hf hx), ite_eq_right hx, ite_eq_right]
    · simp
    · intro h
      simp [h, bandPart] at hx

/-- **The bottom pays for bad separation.** Let `U` be an up-set that meets the band `i` in
`upper i`, and `c = 1 - P(U)`. Then `E[L (c - L)₊; band] ≤ P(U) P(bot)`. -/
theorem bandInt_price_bot (hp : FullSupport p) (hf : Monotone f) (hU : IsUpperSet U)
    (hUl : .lower i ∉ U) (hUu : .upper i ∈ U) :
    bandInt p f i (fun t => t * max (1 - bernProb p (f ⁻¹' U) - t) 0) ≤
      bernProb p (f ⁻¹' U) * bernProb p (f ⁻¹' {.bot}) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, u = bernProb p (f ⁻¹' U) := ⟨_, rfl⟩
  have hκ := isMediator_dualTest hp.isBias (monotone_bandLevel hp f i) (hU.preimage hf)
  set κ := dualTest p (f ⁻¹' U) (bandLevel p f i)
  let χ : ℝ → ℝ := fun t => if t < 1 - u then 1 else 0
  have hχ : ∀ t, 0 ≤ χ t := fun t => by simp only [χ]; split_ifs <;> norm_num
  have h1 := bandInt_le_bernExp_mediator hp hf hUl hUu hκ hχ
  -- the down-set `N` of the outcomes with `bot`, or with `lower i` and a level below `c`
  let N : (ι → Bool) → ℝ := fun x => (if f x ∈ ({.bot} : Set DoubleDiamond) then 1 else 0) +
    if f x = .lower i then χ (bandLevel p f i x) else 0
  have hN : Monotone fun x => -N x := by
    intro x y hxy
    have hL := monotone_bandLevel hp f i hxy
    have hfxy := hf hxy
    refine neg_le_neg ?_
    simp only [N, χ]
    rcases hy : f y with _ | j | j | _ <;> rcases hx : f x with _ | k | k | _ <;>
      rw [hx, hy] at hfxy <;> simp only [DoubleDiamond.le_iff, DoubleDiamond.rank] at hfxy <;>
      simp_all <;> split_ifs <;> simp_all; linarith
  have h2 := hκ.le_bernExp_mul _ hN
  rw [bernExp_neg, ← hu] at h2
  have h3 : bernExp p N = bernProb p (f ⁻¹' {.bot}) + bandInt p f i fun t => t * χ t := by
    rw [← bernExp_lower_eq_bandInt hp hf, bernProb_preimage, ← bernExp_add]
  have h4 : bernExp p (fun x => if f x = .lower i then χ (bandLevel p f i x) * κ x else 0) ≤
      bernExp p fun x => N x * κ x := by
    refine bernExp_mono hp.isBias fun x => ?_
    have := (hκ.mem_Icc x).1
    simp only [N]
    split_ifs <;> simp_all
  have h5 : bernExp p (fun x => -N x * κ x) = -bernExp p fun x => N x * κ x := by
    rw [← bernExp_neg]
    exact bernExp_congr p fun x => by ring
  rw [h5, h3] at h2
  have h6 : (fun t => t * max (1 - u - t) 0) =
      (fun t => t * (1 - t) * χ t) - u • fun t => t * χ t := by
    ext t
    simp only [χ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith)]
      ring
  rw [← hu, h6, map_sub, map_smul, smul_eq_mul]
  linarith

/-- **The top pays for bad separation.** Let `U` be an up-set that meets the band `i` in
`upper i`, and `c = 1 - P(U)`. Then `E[(1 - L) (L - c)₊; band] ≤ (1 - P(U)) P(top)`. -/
theorem bandInt_price_top (hp : FullSupport p) (hf : Monotone f) (hU : IsUpperSet U)
    (hUl : .lower i ∉ U) (hUu : .upper i ∈ U) :
    bandInt p f i (fun t => (1 - t) * max (t - (1 - bernProb p (f ⁻¹' U))) 0) ≤
      (1 - bernProb p (f ⁻¹' U)) * bernProb p (f ⁻¹' {.top}) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, u = bernProb p (f ⁻¹' U) := ⟨_, rfl⟩
  have hκ := isMediator_dualTest hp.isBias (monotone_bandLevel hp f i) (hU.preimage hf)
  set κ := dualTest p (f ⁻¹' U) (bandLevel p f i)
  let χ : ℝ → ℝ := fun t => if 1 - u < t then 1 else 0
  have hχ : ∀ t, 0 ≤ χ t := fun t => by simp only [χ]; split_ifs <;> norm_num
  have h1 := bandInt_le_bernExp_mediator hp hf hUl hUu hκ hχ
  have h1' := bernExp_mediator_eq hp hf hUl hUu hκ χ
  -- the up-set `N` of the outcomes with `top`, or with `upper i` and a level above `c`
  let N : (ι → Bool) → ℝ := fun x => (if f x ∈ ({.top} : Set DoubleDiamond) then 1 else 0) +
    if f x = .upper i then χ (bandLevel p f i x) else 0
  have hN : Monotone N := by
    intro x y hxy
    have hL := monotone_bandLevel hp f i hxy
    have hfxy := hf hxy
    simp only [N, χ]
    rcases hy : f y with _ | j | j | _ <;> rcases hx : f x with _ | k | k | _ <;>
      rw [hx, hy] at hfxy <;> simp only [DoubleDiamond.le_iff, DoubleDiamond.rank] at hfxy <;>
      simp_all <;> split_ifs <;> simp_all; linarith
  have h2 := hκ.le_bernExp_mul _ hN
  rw [← hu] at h2
  have h3 : bernExp p N = bernProb p (f ⁻¹' {.top}) + bandInt p f i fun t => (1 - t) * χ t := by
    rw [← bernExp_upper_eq_bandInt hp hf, bernProb_preimage, ← bernExp_add]
  have h4 : bernExp p (fun x => N x * κ x) ≤ bernProb p (f ⁻¹' {.top}) +
      (bandInt p f i (fun t => (1 - t) * χ t) -
        bernExp p fun x => if f x = .lower i then χ (bandLevel p f i x) * κ x else 0) := by
    rw [← h1', bernProb_preimage, ← bernExp_sub, ← bernExp_add]
    refine bernExp_mono hp.isBias fun x => ?_
    have h01 := hκ.mem_Icc x
    simp only [N]
    rcases hfx : f x with _ | j | j | _
    · simp [bandPart]
    · by_cases hj : j = i <;> simp [bandPart, hj]
    · by_cases hj : j = i <;> simp [bandPart, hj]
    · simpa [bandPart] using h01.2
  rw [h3] at h2
  have h6 : (fun t => (1 - t) * max (t - (1 - u)) 0) = (u - 1) • (fun t => (1 - t) * χ t) +
      fun t => t * (1 - t) * χ t := by
    ext t
    simp only [χ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith)]
      ring
  rw [← hu, h6, map_add, map_smul, smul_eq_mul]
  linarith

end Price

/-! ### The cut -/

/-- **Harris' inequality for the levels of both bands.** For decreasing functions `φ`, `ψ` with
values in `[0, 1]` compare the decreasing functions that are `1` below their band, `φ(L)` or `ψ(L)`
on it, and `0` above it. -/
theorem bandInt_cut (hp : FullSupport p) (hf : Monotone f) (i : Bool) {φ ψ : ℝ → ℝ}
    (hφ : Antitone φ) (hψ : Antitone ψ) (hφ01 : ∀ t, φ t ∈ Set.Icc (0 : ℝ) 1)
    (hψ01 : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) :
    (bernProb p (f ⁻¹' {.bot, .lower (!i)}) + bandInt p f i φ) *
        (bernProb p (f ⁻¹' {.bot, .lower i}) + bandInt p f (!i) ψ) ≤
      bernProb p (f ⁻¹' {.bot}) + bandInt p f i (fun t => t * φ t) +
        bandInt p f (!i) fun t => t * ψ t := by
  classical
  let A : Bool → (ℝ → ℝ) → (ι → Bool) → ℝ := fun j χ x =>
    (if f x ∈ ({.bot, .lower (!j)} : Set DoubleDiamond) then 1 else 0) +
      if bandPart j (f x) = 1 then χ (bandLevel p f j x) else 0
  have hA : ∀ (j : Bool) {χ : ℝ → ℝ}, Antitone χ → (∀ t, χ t ∈ Set.Icc (0 : ℝ) 1) →
      Antitone (A j χ) := by
    intro j χ hχ h01 x y hxy
    have hL := hχ (monotone_bandLevel hp f j hxy)
    obtain ⟨h1, h1'⟩ := h01 (bandLevel p f j x)
    obtain ⟨h2, h2'⟩ := h01 (bandLevel p f j y)
    have hfxy := hf hxy
    simp only [A]
    rcases hy : f y with _ | k | k | _ <;> rcases hx : f x with _ | l | l | _ <;>
      rw [hx, hy] at hfxy <;> simp only [DoubleDiamond.le_iff, DoubleDiamond.rank] at hfxy <;>
      simp_all [bandPart] <;> split_ifs <;> first | linarith | simp_all
  have hE : ∀ (j : Bool) (χ : ℝ → ℝ), bernExp p (A j χ) =
      bernProb p (f ⁻¹' {.bot, .lower (!j)}) + bandInt p f j χ := fun j χ => by
    rw [bandInt_apply, bernProb_preimage, ← bernExp_add]
  have h := bernCov_nonneg_of_antitone hp.isBias (hA i hφ hφ01) (hA (!i) hψ hψ01)
  rw [bernCov, hE, hE, Bool.not_not, sub_nonneg] at h
  refine h.trans_eq ?_
  rw [← bernExp_lower_eq_bandInt hp hf, ← bernExp_lower_eq_bandInt hp hf, bernProb_preimage,
    ← bernExp_add, ← bernExp_add]
  refine bernExp_congr p fun x => ?_
  simp only [A]
  rcases hfx : f x with _ | j | j | _
  · simp [bandPart]
  · cases i <;> cases j <;> simp [bandPart]
  · cases i <;> cases j <;> simp [bandPart]
  · simp [bandPart]

end PosetLaws.Laws
