/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Tools.Probability.PenaltyProjection

/-!
# A separating event between two increasing events

Let `F`, `L` and `Wᵢ` be increasing events of independent bits with biases in `(0, 1)`. Suppose
that `F` lies in `L` up to a small probability, and that each `Wᵢ` is nearly uncorrelated with `F`
or with `L`. Then there is an increasing event `Z` that lies nearly between `F` and `L` and is
nearly uncorrelated with every `Wᵢ` (`exists_separatingEvent`), with explicit errors. This is the
robust form of `exists_isUpperSet_between`.

The proof projects the indicator of `F` with a penalty `t` for the covariance with the sum of the
events `Wᵢ` of the second kind (`penaltyProj`). This gives an increasing function `h` with values
in `[0, 1]`, and `Z = {s ≤ h}` for a good height `s`. A good height exists because the covariance
of a cut with an increasing function, averaged over the heights in an interval, is at most the
covariance of `h` (`exists_cut_bernCov_le`, from the layers of a finite weight,
`exists_cut_sum_le`).

Source: *Monotone Functions of Independent Bits*, the chapter on the nearest increasing function.
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset BernoulliCube

/-! ### Cutting a function at a good height -/

/-- For a weight `a` of total zero and a function `h` there is a height `s ∈ (l, r]` at which the
weight of the cut `{s ≤ h}` is at most the average over `(l, r]`: the integral of `a` against `h`
clamped to `[l, r]`, divided by `r - l`. -/
theorem exists_cut_sum_le {α : Type*} [Fintype α] {a : α → ℝ} (h0 : ∑ x, a x = 0) (h : α → ℝ)
    {l r : ℝ} (hlr : l < r) : ∃ s ∈ Set.Ioc l r,
      (r - l) * ∑ x, {x | s ≤ h x}.indicator a x ≤ ∑ x, a x * max l (min r (h x)) := by
  classical
  -- the lightest cut; there are finitely many cuts
  obtain ⟨Z, ⟨s, hs, rfl⟩, hmin⟩ := Set.exists_min_image
    ((fun s => {x | s ≤ h x}) '' Set.Ioc l r) (fun Z : Set α => ∑ x, Z.indicator a x)
    (Set.toFinite _) ((Set.nonempty_Ioc.2 hlr).image _)
  refine ⟨s, hs, ?_⟩
  set g := ∑ x, {x | s ≤ h x}.indicator a x
  -- two more points, with the weights `g` at the height `l` and `-g` at the height `r`
  have key := sum_mul_nonneg_of_threshold
    (Sum.elim a fun b : Bool => if b then -g else g)
    (Sum.elim (fun x => max l (min r (h x))) fun b : Bool => if b then r else l)
    (by simp [Fintype.sum_sum_type, h0]) fun t => ?_
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, ite_true,
      Bool.false_eq_true, ite_false] at key
    linarith
  · simp only [Fintype.sum_sum_type, Set.indicator_apply, Set.mem_ofPred_eq, Sum.elim_inl,
      Sum.elim_inr, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rcases le_or_gt t l with hl | hl
    · simp [hl, hl.trans hlr.le, h0]
    · rcases le_or_gt t r with hr | hr
      · have := hmin _ ⟨t, ⟨hl, hr⟩, rfl⟩
        simp only [Set.indicator_apply, Set.mem_ofPred_eq] at this
        simp only [le_max_iff, le_min_iff, hl.not_ge, hr, true_and, false_or, ite_true, ite_false,
          add_zero]
        linarith
      · simp [hl.not_ge, hr.not_ge]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}

/-- **A good height**: for increasing `h` and `u` there is `s ∈ (l, r]` such that the covariance
of the event `{s ≤ h}` with `u` is at most `Cov(h, u) / (r - l)`. -/
theorem exists_cut_bernCov_le (hp : IsBias p) {h u : (ι → Bool) → ℝ} (hh : Monotone h)
    (hu : Monotone u) {l r : ℝ} (hlr : l < r) : ∃ s ∈ Set.Ioc l r,
      (r - l) * bernCov p ({x | s ≤ h x}.indicator 1) u ≤ bernCov p h u := by
  have hcov : ∀ φ : (ι → Bool) → ℝ,
      bernCov p φ u = ∑ x, bernWeight p x * (u x - bernExp p u) * φ x := fun φ => by
    rw [bernCov_comm, bernCov_eq_bernExp_sub_mul]
    exact sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  obtain ⟨s, hs, hle⟩ := exists_cut_sum_le (a := fun x => bernWeight p x * (u x - bernExp p u))
    (by simpa using (hcov fun _ => 1).symm.trans (bernCov_const_left p 1 u)) h hlr
  refine ⟨s, hs, ?_⟩
  have e : bernCov p ({x | s ≤ h x}.indicator 1) u = ∑ x, {x | s ≤ h x}.indicator
      (fun x => bernWeight p x * (u x - bernExp p u)) x := by
    rw [hcov]
    exact sum_congr rfl fun x _ => by by_cases hx : s ≤ h x <;> simp [hx]
  rw [e]
  refine hle.trans ?_
  rw [← hcov fun x => max l (min r (h x))]
  -- `h` minus the clamped function is increasing
  refine bernCov_le_bernCov_of_monotone_sub hp (fun x y hxy => ?_) hu
  have := hh hxy
  rcases le_total (h x) l with h1 | h1 <;> rcases le_total (h x) r with h2 | h2 <;>
    rcases le_total (h y) l with h3 | h3 <;> rcases le_total (h y) r with h4 | h4 <;>
    simp only [min_eq_right, min_eq_left, max_eq_right, max_eq_left, h1, h2, h3, h4, hlr.le] <;>
    linarith

/-! ### The separating event -/

/-- **A separating event.** Let `F`, `L` and `Wᵢ` be increasing events of independent bits with
biases in `(0, 1)`. For the indices in `a` we know the covariances of `Wᵢ` with `F`, with the sum
`α`; for those in `b` the covariances with `L`, with the sum `β`. Then for every `t > 0` and
`s > 0` there is an increasing event `Z` with `P(F \ Z) ≤ 2 s`,
`P(Z \ L) ≤ (P(F \ L) + t β) / s`, and the sum of the covariances of `Z` with all `Wᵢ` is at most
`(α + 1 / (4 t)) / s`. -/
theorem exists_separatingEvent (hp : FullSupport p) {F L : Set (ι → Bool)} (hF : IsUpperSet F)
    (hL : IsUpperSet L) {κ : Type*} {W : κ → Set (ι → Bool)} (hW : ∀ i, IsUpperSet (W i))
    (a b : Finset κ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    ∃ Z, IsUpperSet Z ∧ bernProb p (F \ Z) ≤ 2 * s ∧
      bernProb p (Z \ L) ≤ (bernProb p (F \ L) +
        t * ∑ i ∈ b, bernCov p (L.indicator 1) ((W i).indicator 1)) / s ∧
      ∑ i ∈ a, bernCov p (Z.indicator 1) ((W i).indicator 1) +
          ∑ i ∈ b, bernCov p (Z.indicator 1) ((W i).indicator 1) ≤
        (∑ i ∈ a, bernCov p (F.indicator 1) ((W i).indicator 1) + 1 / (4 * t)) / s := by
  have hb := hp.isBias
  -- the sum of the indicators of the `Wᵢ` over a finite set of indices
  let S : Finset κ → (ι → Bool) → ℝ := fun c x => ∑ i ∈ c, (W i).indicator 1 x
  have hS : ∀ c, Monotone (S c) := fun c x y hxy =>
    sum_le_sum fun i _ => (hW i).monotone_indicator_one hxy
  have hcovS : ∀ (c : Finset κ) (φ : (ι → Bool) → ℝ),
      ∑ i ∈ c, bernCov p φ ((W i).indicator 1) = bernCov p φ (S c) := fun c φ =>
    (bernCov_finset_sum_right p c φ fun i => (W i).indicator 1).symm
  simp only [hcovS]
  have hF1 := hF.monotone_indicator_one (M := ℝ)
  have h01 : ∀ (A : Set (ι → Bool)) (x : ι → Bool), A.indicator (1 : (ι → Bool) → ℝ) x ∈
      Set.Icc (0 : ℝ) 1 := fun A x => by by_cases hx : x ∈ A <;> simp [hx]
  -- the projection with the penalty
  set h := penaltyProj p (S b) t (F.indicator 1) with hh
  have hm : Monotone h := monotone_penaltyProj hp _ _ _
  have h0 : ∀ x, 0 ≤ h x := fun x => by
    simpa using le_penaltyProj hp (hS b) (c := 0) ht.le (fun ω => by simpa using (h01 F ω).1) x
  have hmean : bernExp p h = bernProb p F := bernExp_penaltyProj hp _ _ _
  have horth : ∀ ψ : ℝ → ℝ, bernExp p (fun x => (F.indicator 1 x - h x) * ψ (h x)) =
      t * bernCov p (S b) fun x => ψ (h x) := bernExp_sub_penaltyProj_mul_comp hp _ _ _
  -- the covariances of `h`
  have hcov : bernCov p h (fun x => S a x + S b x) ≤
      bernCov p (F.indicator 1) (S a) + 1 / (4 * t) := by
    rw [bernCov_add_right]
    refine add_le_add (bernCov_penaltyProj_le hp (hS b) ht.le hF1 (hS a)) ?_
    rw [bernCov_comm, le_div_iff₀ (by linarith), mul_comm (4 : ℝ), ← mul_assoc,
      mul_comm (bernCov _ _ _)]
    have h1 : t * bernCov p (S b) h ≤ 1 / 4 := by
      rw [← bernExp_const p (1 / 4)]
      refine (horth id).symm.trans_le (bernExp_mono hb fun x => ?_)
      dsimp only [id]
      linarith [mul_le_mul_of_nonneg_right (h01 F x).2 (h0 x), sq_nonneg (h x - 1 / 2)]
    linarith
  -- outside of `L` the function `h` has little mass
  have hLc : bernExp p (fun x => h x * Lᶜ.indicator 1 x) ≤
      bernProb p (F \ L) + t * bernCov p (L.indicator 1) (S b) := by
    have h1 := (bernExp_sub_penaltyProj_mul_mem hp (hS b) ht.le hF1 hL.monotone_indicator_one).2
    have h2 : bernExp p (fun x => h x * Lᶜ.indicator 1 x) =
        bernExp p h - bernExp p fun x => h x * L.indicator 1 x := by
      rw [← bernExp_sub]
      exact bernExp_congr p fun x => by by_cases hx : x ∈ L <;> simp [hx]
    have h3 : bernExp p (fun x => F.indicator (1 : (ι → Bool) → ℝ) x * L.indicator 1 x) =
        bernProb p (F ∩ L) := bernExp_indicator_mul_indicator p F L
    simp only [sub_mul, bernExp_sub, h3] at h1
    rw [bernCov_comm p (S b)] at h1
    rw [h2, hmean, ← bernProb_inter_add_bernProb_diff p F L]
    linarith
  obtain ⟨c, ⟨hc, hc'⟩, hcut⟩ := exists_cut_bernCov_le hb hm ((hS a).add (hS b))
    (show s < 2 * s by linarith)
  have hc0 : 0 < c := hs.trans hc
  refine ⟨{x | c ≤ h x}, fun x y hxy hx => le_trans hx (hm hxy), ?_, ?_, ?_⟩
  · -- the residual has no positive mass on the down-set `{h < c}`
    have h1 : bernCov p (S b) (fun x => if h x < c then 1 else 0) ≤ 0 :=
      bernCov_nonpos hb (hS b) fun x y hxy => by
        have := hm hxy
        split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith
    have h2 := (horth fun y => if y < c then 1 else 0).trans_le
      (mul_nonpos_of_nonneg_of_nonpos ht.le h1)
    refine le_trans ?_ hc'
    rw [← bernExp_const p c]
    have h3 : bernProb p (F \ {x | c ≤ h x}) ≤ bernExp p (fun x =>
        (F.indicator 1 x - h x) * (if h x < c then 1 else 0) + c) := by
      refine bernExp_mono hb fun x => ?_
      by_cases hx : h x < c
      · by_cases hF : x ∈ F <;> simp [hx, hF] <;> linarith [h0 x]
      · simp [hx, not_lt.1 hx, hc0.le]
    rw [bernExp_add, bernExp_const] at h3
    rw [bernExp_const]
    linarith
  · rw [le_div_iff₀' hs]
    refine le_trans ?_ hLc
    rw [bernProb_def, ← bernExp_const_mul]
    refine bernExp_mono hb fun x => ?_
    by_cases hL : x ∈ L
    · simp [hL]
    · by_cases hx : c ≤ h x
      · simp [hL, hx]
        linarith
      · simp [hL, hx, h0 x]
  · rw [le_div_iff₀' hs, ← bernCov_add_right]
    refine le_trans ?_ (hcut.trans hcov)
    exact (by ring : _ = _).le

end PosetLaws.Tools
