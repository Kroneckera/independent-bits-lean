/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.EssentialCoordinates
public import BernoulliCube.Pinned

/-!
# Zero covariance

See `GUIDE.md`, section 18.

* `mul_influence_mul_influence_le_bernCov`: for increasing `f`, `g` and probabilities in `[0, 1]`,
  `pᵢ (1 - pᵢ) Iᵢ(f) Iᵢ(g) ≤ Cov(f, g)` for every coordinate `i`.
* `bernCov_eq_zero_iff_of_monotone`, `bernCov_indicator_eq_zero_iff`: under a Bernoulli product
  with all probabilities strictly between `0` and `1`, two increasing functions (events) are
  uncorrelated exactly when no coordinate is essential (pivotal) for both. So two increasing events
  are independent exactly when they are decided by two disjoint sets of coordinates
  (`bernProb_inter_eq_mul_iff_exists_dependsOn`).
* `bernExp_mul_of_forall_coordDeriv_support`, `bernProb_inter_of_forall_not_isPivotal`: the same
  independence relative to the deterministic coordinates. For probabilities in `[0, 1]`, if no
  coordinate with `0 < pᵢ < 1` is essential for both functions on the words of positive weight,
  then they are uncorrelated.
* `bernProb_eq_false_inter`: an event that ignores the coordinate `i` is independent of `xᵢ`;
  for `pᵢ ≤ 1 / 2` at least half of its probability is on `xᵢ = 0`
  (`bernProb_le_two_mul_bernProb_false_inter`).
* `neg_bernCov_indicator_le`, `bernExp_mul_sub_mul_le_bernCov`: two lower bounds for covariances.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Zero covariance -/

/-- Functions of disjoint sets of coordinates are uncorrelated. -/
theorem bernCov_eq_zero_of_dependsOn (p : ι → ℝ) {f g : (ι → Bool) → ℝ} {s t : Set ι}
    (hst : Disjoint s t) (hf : DependsOn f s) (hg : DependsOn g t) : bernCov p f g = 0 := by
  rw [bernCov, bernExp_mul_of_dependsOn p hst hf hg, sub_self]

/-- Two functions are uncorrelated when no coordinate is essential for both. -/
theorem bernCov_eq_zero_of_forall_coordDeriv (p : ι → ℝ) {f g : (ι → Bool) → ℝ}
    (h : ∀ i, (∀ x, coordDeriv f i x = 0) ∨ ∀ x, coordDeriv g i x = 0) : bernCov p f g = 0 :=
  bernCov_eq_zero_of_dependsOn p (Set.disjoint_left.2 fun i hx hy => by
    obtain ⟨x, hx⟩ := hx
    obtain ⟨y, hy⟩ := hy
    exact (h i).elim (fun h => hx (h x)) fun h => hy (h y))
    (dependsOn_setOf_coordDeriv_ne_zero f) (dependsOn_setOf_coordDeriv_ne_zero g)

/-- **Covariance along one coordinate, lower bound**: for increasing `f`, `g` and probabilities in
`[0, 1]`, `pᵢ (1 - pᵢ) Iᵢ(f) Iᵢ(g) ≤ Cov(f, g)`. -/
theorem mul_influence_mul_influence_le_bernCov {p : ι → ℝ} (hp : IsBias p)
    {f g : (ι → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) (i : ι) :
    p i * (1 - p i) * influence p f i * influence p g i ≤ bernCov p f g := by
  -- the restrictions of an increasing function to `xᵢ = b` are increasing
  have hm : ∀ {φ : (ι → Bool) → ℝ}, Monotone φ → ∀ b : Bool,
      Monotone (fun x => φ (Function.update x i b)) :=
    fun hφ b x y hxy => hφ (update_le_update_iff.2 ⟨le_rfl, fun j _ => hxy j⟩)
  rw [bernCov_split p f g i]
  exact le_add_of_nonneg_left (add_nonneg
    (mul_nonneg (hp i).1 (bernCov_nonneg hp (hm hf true) (hm hg true)))
    (mul_nonneg (sub_nonneg.2 (hp i).2) (bernCov_nonneg hp (hm hf false) (hm hg false))))

/-- **Zero covariance of increasing functions**: under a Bernoulli product with all probabilities
strictly between `0` and `1`, two increasing functions are uncorrelated exactly when no coordinate
is essential for both. -/
theorem bernCov_eq_zero_iff_of_monotone {p : ι → ℝ} (hp : FullSupport p) {f g : (ι → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) :
    bernCov p f g = 0 ↔ ∀ i, (∀ x, coordDeriv f i x = 0) ∨ ∀ x, coordDeriv g i x = 0 := by
  refine ⟨fun h0 i => ?_, bernCov_eq_zero_of_forall_coordDeriv p⟩
  by_contra hi
  simp only [not_or, not_forall] at hi
  have hpos : 0 < p i * (1 - p i) * influence p f i * influence p g i :=
    mul_pos (mul_pos (mul_pos (hp i).1 (sub_pos.2 (hp i).2)) ((influence_pos_iff hp hf).2 hi.1))
      ((influence_pos_iff hp hg).2 hi.2)
  exact (hpos.trans_le (mul_influence_mul_influence_le_bernCov hp.isBias hf hg i)).ne' h0

/-- **Zero covariance of increasing events**: under a Bernoulli product
with all probabilities strictly between `0` and `1`, two increasing events have covariance zero
exactly when no coordinate can be pivotal for both. -/
theorem bernCov_indicator_eq_zero_iff {p : ι → ℝ} (hp : FullSupport p) {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    bernCov p (A.indicator 1) (B.indicator 1) = 0 ↔
      ∀ i, (∀ x, ¬IsPivotal A i x) ∨ ∀ x, ¬IsPivotal B i x := by
  simp only [bernCov_eq_zero_iff_of_monotone hp hA.monotone_indicator_one
    hB.monotone_indicator_one, coordDeriv_indicator_eq_zero_iff]

/-- **Independent increasing events look at disjoint sets of bits**: under biases in `(0, 1)`, two
increasing events are independent if and only if they are decided by two disjoint sets of bits. -/
theorem bernProb_inter_eq_mul_iff_exists_dependsOn {p : ι → ℝ} (hp : FullSupport p)
    {A B : Set (ι → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    bernProb p (A ∩ B) = bernProb p A * bernProb p B ↔
      ∃ I J : Set ι, Disjoint I J ∧ DependsOn (· ∈ A) I ∧ DependsOn (· ∈ B) J := by
  rw [← sub_eq_zero, ← bernCov_indicator_one]
  constructor
  · intro h
    rw [bernCov_indicator_eq_zero_iff hp hA hB] at h
    refine ⟨_, _, Set.disjoint_left.2 ?_, dependsOn_setOf_isPivotal A,
      dependsOn_setOf_isPivotal B⟩
    rintro i ⟨x, hx⟩ ⟨y, hy⟩
    exact (h i).elim (fun h => h x hx) fun h => h y hy
  · rintro ⟨I, J, h, hI, hJ⟩
    exact bernCov_eq_zero_of_dependsOn p h (dependsOn_indicator_one hI) (dependsOn_indicator_one hJ)

/-! ### Deterministic coordinates -/

/-- **Independence relative to the deterministic coordinates**: for probabilities in `[0, 1]`, if
no coordinate `i` with `0 < pᵢ < 1` is essential for both `f` and `g` on the words of positive
weight, then `f` and `g` are uncorrelated. -/
theorem bernExp_mul_of_forall_coordDeriv_support {p : ι → ℝ} (hp : IsBias p)
    {f g : (ι → Bool) → ℝ}
    (h : ∀ i, 0 < p i → p i < 1 → (∀ x, 0 < bernWeight p x → coordDeriv f i x = 0) ∨
      ∀ x, 0 < bernWeight p x → coordDeriv g i x = 0) :
    bernExp p (fun x => f x * g x) = bernExp p f * bernExp p g := by
  -- after pinning, a coordinate essential for `f` or `g` is random and essential on the support
  have key : ∀ {φ : (ι → Bool) → ℝ} {i : ι} {x : ι → Bool},
      coordDeriv (fun x => φ (pin p x)) i x ≠ 0 →
        (0 < p i ∧ p i < 1) ∧ coordDeriv φ i (pin p x) ≠ 0 := fun {φ i x} hx => by
    by_cases h01 : p i = 0 ∨ p i = 1
    · simp [coordDeriv_apply, pin_update, h01] at hx
    · push Not at h01
      refine ⟨⟨(hp i).1.lt_of_ne' h01.1, (hp i).2.lt_of_ne h01.2⟩, ?_⟩
      simpa [coordDeriv_apply, pin_update, h01] using hx
  have hst : Disjoint {i | ∃ x, coordDeriv (fun x => f (pin p x)) i x ≠ 0}
      {i | ∃ x, coordDeriv (fun x => g (pin p x)) i x ≠ 0} := by
    refine Set.disjoint_left.2 fun i hx hy => ?_
    obtain ⟨x, hx⟩ := hx
    obtain ⟨y, hy⟩ := hy
    obtain ⟨hi, hx⟩ := key hx
    rcases h i hi.1 hi.2 with h1 | h2
    · exact hx (h1 _ (bernWeight_pin_pos hp x))
    · exact (key hy).2 (h2 _ (bernWeight_pin_pos hp y))
  rw [← bernExp_comp_pin p f, ← bernExp_comp_pin p g,
    ← bernExp_comp_pin p (fun x => f x * g x)]
  exact bernExp_mul_of_dependsOn p hst (dependsOn_setOf_coordDeriv_ne_zero _)
    (dependsOn_setOf_coordDeriv_ne_zero _)

/-- **Independence of events relative to the deterministic coordinates**: for probabilities in
`[0, 1]`, if no coordinate `i` with `0 < pᵢ < 1` can be pivotal for both `A` and `B` at words of
positive weight, then `A` and `B` are independent. -/
theorem bernProb_inter_of_forall_not_isPivotal {p : ι → ℝ} (hp : IsBias p)
    {A B : Set (ι → Bool)}
    (h : ∀ i, 0 < p i → p i < 1 → (∀ x, 0 < bernWeight p x → ¬IsPivotal A i x) ∨
      ∀ x, 0 < bernWeight p x → ¬IsPivotal B i x) :
    bernProb p (A ∩ B) = bernProb p A * bernProb p B := by
  rw [← bernExp_indicator_mul_indicator]
  refine bernExp_mul_of_forall_coordDeriv_support hp fun i h0 h1 => ?_
  simpa only [coordDeriv_indicator_eq_zero_iff] using h i h0 h1

/-- For an event that does not depend on the coordinate `i`, the part with `i` closed has
probability `(1 - pᵢ)` times the probability of the event. -/
theorem bernProb_eq_false_inter (p : ι → ℝ) {i : ι} {D : Set (ι → Bool)}
    (hD : ∀ x b, Function.update x i b ∈ D ↔ x ∈ D) :
    bernProb p ({x | x i = false} ∩ D) = (1 - p i) * bernProb p D := by
  have hi : DependsOn ({x : ι → Bool | x i = false}.indicator (1 : (ι → Bool) → ℝ)) {i} :=
    fun x y h => by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, h i (Set.mem_singleton i)]
  have hD' : DependsOn (D.indicator (1 : (ι → Bool) → ℝ)) {i}ᶜ := fun x y h => by
    have hy : Function.update x i (y i) = y := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj, h j hj]
    have hxy : x ∈ D ↔ y ∈ D := by rw [← hy, hD]
    classical
    simp only [Set.indicator_apply, Pi.one_apply, hxy]
  rw [← bernProb_eq_false p i, ← bernExp_indicator_mul_indicator]
  exact bernExp_mul_of_dependsOn p disjoint_compl_right hi hD'

/-- An event that does not depend on the coordinate `i` has at most twice the probability of its
part with `i` closed, if `pᵢ ≤ 1 / 2`. -/
theorem bernProb_le_two_mul_bernProb_false_inter {p : ι → ℝ} (hp : IsBias p) {i : ι}
    (hi : p i ≤ 1 / 2) {D : Set (ι → Bool)} (hD : ∀ x b, Function.update x i b ∈ D ↔ x ∈ D) :
    bernProb p D ≤ 2 * bernProb p ({x | x i = false} ∩ D) := by
  rw [bernProb_eq_false_inter p hD]
  linarith [mul_nonneg (bernProb_nonneg hp D) (sub_nonneg.2 hi)]

/-! ### Lower bounds for covariances -/

/-- A covariance of two indicators is at least `-P(D)`. -/
theorem neg_bernCov_indicator_le {p : ι → ℝ} (hp : IsBias p) (D D' : Set (ι → Bool)) :
    -bernCov p (D.indicator 1) (D'.indicator 1) ≤ bernProb p D := by
  rw [bernCov_indicator_one, neg_sub, sub_le_iff_le_add]
  exact le_add_of_le_of_nonneg (mul_le_of_le_one_right (bernProb_nonneg hp D)
    (bernProb_le_one hp D')) (bernProb_nonneg hp (D ∩ D'))

/-- **Covariance with an independent factor.** Let `j ≥ 0` read the coordinates in `s`, and `f`,
`f'`, `t` those in a disjoint set `s'`, with `f - f'` vanishing where `t` does not equal `1`, and
`f'`, `t` increasing. Then `E[j (f - f')] (1 - E t) ≤ Cov(f, j t)`. -/
theorem bernExp_mul_sub_mul_le_bernCov {p : ι → ℝ} (hp : IsBias p)
    {j f f' t : (ι → Bool) → ℝ} {s s' : Set ι} (hss : Disjoint s s') (hj : DependsOn j s)
    (hf : DependsOn f s') (hf' : DependsOn f' s') (ht : DependsOn t s') (hj0 : ∀ y, 0 ≤ j y)
    (hf'm : Monotone f') (htm : Monotone t) (hft : ∀ y, (f y - f' y) * t y = f y - f' y) :
    bernExp p (fun y => j y * (f y - f' y)) * (1 - bernExp p t) ≤
      bernCov p f fun y => j y * t y := by
  have hfs : DependsOn (fun y => f y - f' y) s' := fun _ _ h => by simp only [hf h, hf' h]
  have hft' : DependsOn (fun y => f y * t y) s' := fun _ _ h => by simp only [hf h, ht h]
  -- `Cov(f, j t) = E j Cov(f, t)` and `Cov(f, t) = E[f - f'] (1 - E t) + Cov(f', t)`
  have hcov : bernCov p f (fun y => j y * t y) = bernExp p j * bernCov p f t := by
    simp only [bernCov]
    rw [bernExp_congr p fun y => mul_left_comm (f y) (j y) (t y),
      bernExp_mul_of_dependsOn p hss hj hft', bernExp_mul_of_dependsOn p hss hj ht]
    ring
  have hsplit : bernCov p f t =
      bernExp p (fun y => f y - f' y) * (1 - bernExp p t) + bernCov p f' t := by
    have hE := bernExp_congr p hft
    have := bernCov_sub_left p f f' t
    simp only [bernCov] at this ⊢
    rw [hE] at this
    linarith
  rw [bernExp_mul_of_dependsOn p hss hj hfs, hcov, hsplit, mul_add, ← mul_assoc]
  exact le_add_of_nonneg_right (mul_nonneg (bernExp_nonneg hp hj0) (bernCov_nonneg hp hf'm htm))

end BernoulliCube
