/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.OpenWeight
public import PosetLaws.Laws.Reading
public import PosetLaws.Mk.Cubic.PairRank
public import PosetLaws.Mk.Region
public import PosetLaws.Tools.Probability.ProfileCount

/-!
# Polynomials with coefficients at profiles, evaluated at the biases

Let `f` be a map of independent bits with the biases `p` into the star `Mₖ`, and write `o`, `w`,
`e₂` and `e₃` for the masses of the poles and the elementary symmetric functions of the colors of
its law. Two or three independent copies of the bits have a given pair or triple of values with a
probability that depends only on its profile, so a count of pairs or triples by profiles gives a
probability.

Statements in words:
* the coefficients `pairH` give `H = o w - e₂` (`evalPair_pairH`), and the coefficients `e3Count`
  give `e₃` (`sum_e3Count_mul_profileWeight`);
* let `φ` be a function of the profiles of pairs. The coefficients
  `ν ↦ ∑ φ (ν - S)`, with the sum over the sets `S ≤ ν` with the value `a`, give the product of the
  mass of `a` and of the value for `φ` (`sum_profileConv_mul_profileWeight`).

See `GUIDE.md` §§3.5–3.8.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws PosetLaws.Tools

variable {k : ℕ} {ι : Type*} [Fintype ι]

/-- The weights of the profiles are nonnegative for biases in `[0, 1]`. -/
theorem profileWeight_nonneg {n : ℕ} {p : ι → ℝ} (hp : IsBias p) (γ : ι → ℕ) :
    0 ≤ profileWeight n p γ :=
  prod_nonneg fun c _ => mul_nonneg (pow_nonneg (hp c).1 _) (pow_nonneg (sub_nonneg.2 (hp c).2) _)

/-- The weights of the profiles are positive for biases in `(0, 1)`. -/
theorem profileWeight_pos {n : ℕ} {p : ι → ℝ} (hp : FullSupport p) (γ : ι → ℕ) :
    0 < profileWeight n p γ :=
  prod_pos fun c _ => mul_pos (pow_pos (hp c).1 _) (pow_pos (sub_pos.2 (hp c).2) _)

variable [DecidableEq ι]

/-- The value of a nonnegative function of the profiles is nonnegative. -/
theorem evalPair_nonneg {p : ι → ℝ} (hp : IsBias p) {φ : (ι → ℕ) → ℝ} (hφ : ∀ μ, 0 ≤ φ μ) :
    0 ≤ evalPair p φ :=
  sum_nonneg fun μ _ => mul_nonneg (hφ μ) (profileWeight_nonneg hp μ)

/-- The evaluation of a difference of coefficients is the difference of the evaluations. -/
theorem evalPair_sub (p : ι → ℝ) (φ ψ : (ι → ℕ) → ℝ) :
    evalPair p (φ - ψ) = evalPair p φ - evalPair p ψ := by
  simp only [evalPair, Pi.sub_apply, sub_mul, sum_sub_distrib]

/-! ### Weights of sets -/

/-- The weight of two sets is the weight of their profile. -/
theorem bernWeight_onesPoint_mul (p : ι → ℝ) (x y : Finset ι) :
    bernWeight p (onesPoint x) * bernWeight p (onesPoint y) =
      profileWeight 2 p (pairProfile x y) := by
  have h := prod_bernWeight_eq_profile p ![onesPoint x, onesPoint y]
  rw [Fin.prod_univ_two] at h
  refine h.trans (prod_congr rfl fun c _ => ?_)
  have hc : tupleProfile ![onesPoint x, onesPoint y] c = pairProfile x y c := by
    rw [tupleProfile, card_filter, Fin.sum_univ_two]
    simp [pairProfile]
  rw [hc, Fintype.card_fin]

/-- The weight of a set and of the profile of a pair is the weight of the sum of the profiles. -/
theorem bernWeight_onesPoint_mul_profileWeight (p : ι → ℝ) (S : Finset ι) {μ : ι → ℕ}
    (hμ : IsPairProfile μ) :
    bernWeight p (onesPoint S) * profileWeight 2 p μ = profileWeight 3 p (setProfile S + μ) := by
  rw [bernWeight, profileWeight, profileWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  have hμc := hμ c
  by_cases hc : c ∈ S
  · rw [Pi.add_apply, setProfile, ite_eq_left hc, show 3 - (1 + μ c) = 2 - μ c by omega, pow_add,
      pow_one, mul_assoc]
    simp [hc]
  · rw [Pi.add_apply, setProfile, ite_eq_right hc, show 3 - (0 + μ c) = 2 - μ c + 1 by omega,
      zero_add, pow_succ']
    simp [hc, mul_left_comm]

/-- The mean of a function of the value of a map, as a sum over the sets of the bits that are on. -/
theorem sum_bernWeight_mul (p : ι → ℝ) (f : (ι → Bool) → Mk k) (g : Mk k → ℝ) :
    ∑ S, bernWeight p (onesPoint S) * g (f (onesPoint S)) = ∑ v, readingLaw p f v * g v := by
  rw [sum_readingLaw_mul, bernExp, ← (openSetEquiv ι).symm.sum_comp]
  rfl

/-! ### Pairs and triples of the values -/

/-- The pairs with a property of their values, counted by profiles, give the probability of the
property for two independent copies. -/
theorem sum_card_pairProfile_mul_profileWeight (p : ι → ℝ) (f : (ι → Bool) → Mk k)
    (Q : Mk k → Mk k → Prop) [DecidableRel Q] :
    ∑ μ ∈ profilesOf ι 2, (#{q : Finset ι × Finset ι | pairProfile q.1 q.2 = μ ∧
        Q (f (onesPoint q.1)) (f (onesPoint q.2))} : ℝ) * profileWeight 2 p μ =
      ∑ a, ∑ b, readingLaw p f a * readingLaw p f b * if Q a b then 1 else 0 := by
  calc _ = ∑ q : Finset ι × Finset ι, bernWeight p (onesPoint q.1) * bernWeight p (onesPoint q.2) *
        if Q (f (onesPoint q.1)) (f (onesPoint q.2)) then 1 else 0 := by
        rw [← sum_fiberwise_of_maps_to (g := fun q : Finset ι × Finset ι => pairProfile q.1 q.2)
          (t := profilesOf ι 2) fun q _ => mem_profilesOf.2 (isPairProfile_pairProfile q.1 q.2)]
        refine sum_congr rfl fun μ _ => ?_
        rw [← filter_filter, natCast_card_filter, sum_mul]
        refine sum_congr rfl fun q hq => ?_
        rw [bernWeight_onesPoint_mul, (mem_filter.1 hq).2, mul_comm]
    _ = _ := by
        simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum]
        rw [sum_bernWeight_mul p f fun a => ∑ T, bernWeight p (onesPoint T) *
          if Q a (f (onesPoint T)) then 1 else 0]
        exact sum_congr rfl fun a _ => congrArg _ (sum_bernWeight_mul p f fun b =>
          if Q a b then 1 else 0)

/-- **The coefficients of `H`**: `pairH` gives `H = o w - e₂`. -/
theorem evalPair_pairH (p : ι → ℝ) (f : (ι → Bool) → Mk k) :
    evalPair p (pairH fun S => f (onesPoint S)) = H (readingLaw p f) := by
  simp only [evalPair, pairH, pairPoleCount, pairColorCount, sub_mul, sum_sub_distrib]
  rw [sum_card_pairProfile_mul_profileWeight p f fun a b => a = .bot ∧ b = .top,
    sum_card_pairProfile_mul_profileWeight p f AtomLT, H, e_two_eq_sum_lt, sum_filter,
    Fintype.sum_prod_type]
  simp [sum_univ_mk]

/-- The weight of three sets is the weight of their profile. -/
theorem bernWeight_onesPoint_mul_mul (p : ι → ℝ) (s : Triple ι) :
    bernWeight p (onesPoint s.1) * (bernWeight p (onesPoint s.2.1) *
      bernWeight p (onesPoint s.2.2)) = profileWeight 3 p (multiplicity s) := by
  rw [bernWeight_onesPoint_mul, multiplicity_eq_add,
    bernWeight_onesPoint_mul_profileWeight p _ (isPairProfile_pairProfile _ _)]

/-- **The coefficients of `e₃`**: `e3Count` gives the third elementary symmetric function of the
colors. -/
theorem sum_e3Count_mul_profileWeight (p : ι → ℝ) (f : (ι → Bool) → Mk k) :
    ∑ ν ∈ profilesOf ι 3, (e3Count (fun S => f (onesPoint S)) ν : ℝ) * profileWeight 3 p ν =
      e 3 (readingLaw p f) := by
  let g (a b c : Mk k) : ℝ := if AtomLT a b ∧ AtomLT b c then 1 else 0
  calc _ = ∑ s : Triple ι, bernWeight p (onesPoint s.1) * (bernWeight p (onesPoint s.2.1) *
        (bernWeight p (onesPoint s.2.2) *
          g (f (onesPoint s.1)) (f (onesPoint s.2.1)) (f (onesPoint s.2.2)))) := by
        rw [← sum_fiberwise_of_maps_to (g := multiplicity) (t := profilesOf ι 3) fun s _ =>
          mem_profilesOf.2 fun c => by simp only [multiplicity]; split_ifs <;> omega]
        refine sum_congr rfl fun ν _ => ?_
        rw [e3Count, ← filter_filter, natCast_card_filter, sum_mul]
        refine sum_congr rfl fun s hs => ?_
        rw [← (mem_filter.1 hs).2, ← bernWeight_onesPoint_mul_mul, mul_comm]
        simp only [g, mul_assoc]
    _ = ∑ a, readingLaw p f a * ∑ b, readingLaw p f b * ∑ c, readingLaw p f c * g a b c := by
        simp only [Fintype.sum_prod_type, ← mul_sum]
        rw [← sum_bernWeight_mul p f fun a => ∑ b, readingLaw p f b *
          ∑ c, readingLaw p f c * g a b c]
        refine sum_congr rfl fun S _ => congrArg _ ?_
        rw [← sum_bernWeight_mul p f fun b => ∑ c, readingLaw p f c * g (f (onesPoint S)) b c]
        exact sum_congr rfl fun T _ => congrArg _ (sum_bernWeight_mul p f _)
    _ = e 3 (readingLaw p f) := by
        rw [e_three_eq_sum_lt, sum_filter, Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, sum_univ_mk, g, not_atomLT_bot_left, not_atomLT_top_left,
          not_atomLT_bot_right, not_atomLT_top_right, atomLT_atom_atom, false_and, and_false,
          ite_false, mul_zero, sum_const_zero, add_zero, zero_add, mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
        split_ifs <;> ring

/-! ### Products with the mass of a value -/

/-- **Products of polynomials**: the coefficients `profileConv f a φ` give the product of the mass
of `a` and of the value for `φ`, if `φ` vanishes outside of the profiles of pairs. -/
theorem sum_profileConv_mul_profileWeight (p : ι → ℝ) (f : (ι → Bool) → Mk k) (a : Mk k)
    {φ : (ι → ℕ) → ℝ} (hφ : ∀ μ, ¬IsPairProfile μ → φ μ = 0) :
    ∑ ν ∈ profilesOf ι 3, profileConv (fun S => f (onesPoint S)) a φ ν * profileWeight 3 p ν =
      readingLaw p f a * evalPair p φ := by
  have hS : ∀ S : Finset ι, ∑ ν ∈ profilesOf ι 3, (if setProfile S ≤ ν then
      φ (ν - setProfile S) * profileWeight 3 p ν else 0) =
        bernWeight p (onesPoint S) * evalPair p φ := fun S => by
    rw [evalPair, mul_sum]
    refine (sum_of_injOn (fun μ => setProfile S + μ) (fun μ _ μ' _ h => add_left_cancel h)
      (fun μ hμ => ?_) (fun ν _ hν => ite_eq_right_iff.2 fun h => ?_) fun μ hμ => ?_).symm
    · refine mem_coe.2 (mem_profilesOf.2 fun c => ?_)
      have := mem_profilesOf.1 (mem_coe.1 hμ) c
      simp only [Pi.add_apply, setProfile]
      split_ifs <;> omega
    · rw [hφ _ fun hμ => hν ⟨ν - setProfile S, mem_coe.2 (mem_profilesOf.2 hμ),
        setProfile_add_eq_iff.2 ⟨h, rfl⟩⟩, zero_mul]
    · obtain ⟨h1, h2⟩ := setProfile_add_eq_iff.1 (rfl : setProfile S + μ = _)
      rw [ite_eq_left h1, ← h2, ← bernWeight_onesPoint_mul_profileWeight p S (mem_profilesOf.1 hμ),
        mul_left_comm]
  have ha : readingLaw p f a = ∑ S with f (onesPoint S) = a, bernWeight p (onesPoint S) := by
    have h := sum_bernWeight_mul p f fun v => if v = a then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
    rw [← h, sum_filter]
  rw [ha, sum_mul, ← sum_congr rfl fun S _ => hS S, sum_comm]
  refine sum_congr rfl fun ν _ => ?_
  rw [profileConv, ← filter_filter, sum_filter, sum_mul]
  exact sum_congr rfl fun S _ => by split_ifs <;> simp

end PosetLaws.Mk
