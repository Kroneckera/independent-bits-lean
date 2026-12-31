/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Percolation.Undecidability.Hub.Stars

/-!
# The polynomial expansion of the laws of independent stars

Outline: `GUIDE.md` §10.4. Source: the hub undecidability theorem, proof §1 ("An expansion
uniform in the number and asymmetry of stars"), catalog
`docs/06-law-spaces-computability-and-undecidability.md`, §6.4.

Let the star `h` have the arm probabilities `t * a h i` with slopes `a h i ≥ 0`. The mean of an
observable `F` of the terminal partition is a polynomial in the arm probabilities: a sum over the
families `U : H → Finset T` of open arm sets of `∏ (arm probabilities in U) * starCoeff F U`
(`sum_starFamilyLaw_mul_eq`), where `hubPartition U` is the partition when the star `h` has the
open arms `U h`. The Möbius coefficient `starCoeff F U` vanishes if some star has exactly one arm in
`U` (`starCoeff_eq_zero_of_card_eq_one`), is at most `2 ^ |U|` times a bound of `F`
(`abs_starCoeff_le`), and is the value of `F` at the first number of arms where `F` can be nonzero
(`starCoeff_eq_of_armCount_eq`). Hence the terms with at least `l` arms are at most
`c t ^ l exp Γ`, where `Γ = ∑_h ∑_{|X| ≥ 2} 2 ^ |X| ∏_{i ∈ X} a h i` (`slopeGamma`): the slopes
themselves need not be bounded. The coefficient of `t ^ j` is `armCoeff a F j`
(`abs_sum_starFamilyLaw_mul_sub_le`).
-/

@[expose] public section

open BernoulliCube Finset
open scoped Percolation.Partitions

namespace Percolation

/-! ### Arm sets and the Möbius coefficients -/

section Coefficients

variable {T H : Type*} [Fintype H] [DecidableEq H]

/-- The partition of the terminals when the star `h` has the open arms `φ h`. -/
def hubPartition (φ : H → Finset T) : Setoid T :=
  ⨆ h, Setoid.block (φ h : Set T)

/-- The number of arms in a family of arm sets. -/
def armCount (U : H → Finset T) : ℕ :=
  ∑ h, (U h).card

/-- The Möbius coefficient of the observable `F` at the family of arm sets `U`: the alternating
sum of `F` over the subfamilies of `U`. -/
noncomputable def starCoeff (F : Setoid T → ℝ) (U : H → Finset T) : ℝ :=
  ∑ φ ∈ Fintype.piFinset fun h => (U h).powerset,
    (∏ h, (-1 : ℝ) ^ ((U h).card - (φ h).card)) * F (hubPartition φ)

/-- The arm sets of the stars of a cube of the star network. -/
private def armEquiv [Fintype T] [DecidableEq T] : (H × T → Bool) ≃ (H → Finset T) :=
  (Equiv.curry H T Bool).trans (Equiv.piCongrRight fun _ => openSetEquiv T)

omit [Fintype H] [DecidableEq H] in
/-- The arm set of a star in a cube of the star network. -/
private theorem armEquiv_apply [Fintype T] [DecidableEq T] (z : H × T → Bool) (h : H) :
    armEquiv z h = univ.filter fun i => z (h, i) = true :=
  rfl

omit [Fintype H] in
/-- The partition of the terminals of the star network is the partition of its arm sets. -/
private theorem termPartition_eq_hubPartition [Fintype T] [DecidableEq T] (z : H × T → Bool) :
    (Network.starFamily T H).termPartition Sum.inl z = hubPartition (armEquiv z) := by
  rw [Network.termPartition_starFamily]
  exact iSup_congr fun h => congrArg Setoid.block (by ext i; simp [armEquiv_apply])

omit [DecidableEq H] in
/-- The weight of a cube of arms is the product over the stars of the expanded star weights. -/
private theorem bernWeight_star_eq [Fintype T] [DecidableEq T] (p : H → T → ℝ)
    (z : H × T → Bool) :
    bernWeight (fun e : H × T => p e.1 e.2) z =
      ∏ h, ∑ V ∈ univ.filter (fun V : Finset T => armEquiv z h ⊆ V),
        (-1 : ℝ) ^ (V.card - (armEquiv z h).card) * ∏ i ∈ V, p h i := by
  rw [bernWeight, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun h _ => (bernWeight_eq_sum_superset (p h) fun i => z (h, i)).trans
    (Finset.sum_congr rfl fun V hV => ?_)
  exact congrArg (fun k => (-1 : ℝ) ^ k * ∏ i ∈ V, p h i)
    (Finset.card_sdiff_of_subset (Finset.mem_filter.1 hV).2)

/-- **The polynomial expansion** of the mean of an observable of the partition of independent
stars in the arm probabilities. -/
theorem sum_starFamilyLaw_mul_eq [Fintype T] [DecidableEq T] (p : H → T → ℝ) (F : Setoid T → ℝ) :
    ∑ π, starFamilyLaw p π * F π =
      ∑ U : H → Finset T, (∏ h, ∏ i ∈ U h, p h i) * starCoeff F U := by
  have hsum : ∑ π, starFamilyLaw p π * F π =
      ∑ φ : H → Finset T, (∏ h, ∑ V ∈ univ.filter (fun V : Finset T => φ h ⊆ V),
        (-1 : ℝ) ^ (V.card - (φ h).card) * ∏ i ∈ V, p h i) * F (hubPartition φ) := by
    rw [starFamilyLaw_def, (Network.starFamily T H).sum_termLaw_mul Sum.inl _ F, bernExp]
    refine Fintype.sum_equiv armEquiv _ _ fun z => ?_
    rw [bernWeight_star_eq, termPartition_eq_hubPartition]
  rw [hsum]
  simp only [Finset.prod_univ_sum, Finset.sum_mul]
  refine (Finset.sum_comm' (t' := univ)
    (s' := fun U : H → Finset T => Fintype.piFinset fun h => (U h).powerset) ?_).trans ?_
  · intro φ U
    simp only [Finset.mem_univ, true_and, and_true, Fintype.mem_piFinset, Finset.mem_filter,
      Finset.mem_powerset]
  · refine Finset.sum_congr rfl fun U _ => ?_
    rw [starCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Finset.prod_mul_distrib]
    ring

/-- Changing the arm set at `h` changes only the factor of `h` in the sign product. -/
private theorem prod_sign_update (U φ : H → Finset T) (h : H) (v : Finset T) :
    ∏ h', (-1 : ℝ) ^ ((U h').card - (Function.update φ h v h').card) =
      (-1 : ℝ) ^ ((U h).card - v.card) *
        ∏ h' ∈ Finset.univ.erase h, (-1 : ℝ) ^ ((U h').card - (φ h').card) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
  congr 1
  · simp only [Function.update_self]
  · refine Finset.prod_congr rfl fun x hx => ?_
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hx)]

/-- An arm that is alone at its star joins nothing, so its coefficient vanishes. -/
theorem starCoeff_eq_zero_of_card_eq_one (F : Setoid T → ℝ) {U : H → Finset T} {h : H}
    (hU : (U h).card = 1) : starCoeff F U = 0 := by
  classical
  have hsub : ∀ φ ∈ Fintype.piFinset fun h => (U h).powerset, φ h ⊆ U h :=
    fun φ hφ => Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hφ h)
  -- Complementing the arm set at `h` inside `U h` flips the sign and keeps the partition.
  have key : ∀ S : Finset T, S ⊆ U h →
      (-1 : ℝ) ^ ((U h).card - (U h \ S).card) + (-1 : ℝ) ^ ((U h).card - S.card) = 0 := by
    intro S hS
    have hS1 : S.card ≤ 1 := (Finset.card_le_card hS).trans hU.le
    rw [Finset.card_sdiff_of_subset hS, hU]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS1 with h0 | h0 <;> rw [h0] <;> norm_num
  have hupd : ∀ φ ∈ Fintype.piFinset fun h => (U h).powerset,
      hubPartition (Function.update φ h (U h \ φ h)) = hubPartition φ := by
    intro φ hφ
    have h1 : (U h \ φ h).card ≤ 1 := (Finset.card_le_card Finset.sdiff_subset).trans hU.le
    have h2 : (φ h).card ≤ 1 := (Finset.card_le_card (hsub φ hφ)).trans hU.le
    unfold hubPartition
    refine iSup_congr fun h' => ?_
    by_cases hh : h' = h
    · rw [hh, Function.update_self,
        Setoid.block_eq_bot_iff.2 fun _ hx _ hy => Finset.card_le_one.1 h1 _ hx _ hy,
        Setoid.block_eq_bot_iff.2 fun _ hx _ hy => Finset.card_le_one.1 h2 _ hx _ hy]
    · rw [Function.update_of_ne hh]
  unfold starCoeff
  refine Finset.sum_involution (fun φ _ => Function.update φ h (U h \ φ h)) ?_ ?_ ?_ ?_
  · intro φ hφ
    rw [hupd φ hφ, prod_sign_update, ← Finset.mul_prod_erase Finset.univ
      (fun h' => (-1 : ℝ) ^ ((U h').card - (φ h').card)) (Finset.mem_univ h)]
    linear_combination ((∏ h' ∈ Finset.univ.erase h, (-1 : ℝ) ^ ((U h').card - (φ h').card)) *
      F (hubPartition φ)) * key (φ h) (hsub φ hφ)
  · intro φ hφ _ heq
    have h2 := congrArg Finset.card (congrFun heq h)
    rw [Function.update_self, Finset.card_sdiff_of_subset (hsub φ hφ), hU] at h2
    omega
  · intro φ hφ
    refine Fintype.mem_piFinset.2 fun h' => ?_
    by_cases hh : h' = h
    · rw [hh, Function.update_self]
      exact Finset.mem_powerset.2 Finset.sdiff_subset
    · rw [Function.update_of_ne hh]
      exact Fintype.mem_piFinset.1 hφ h'
  · intro φ hφ
    rw [Function.update_idem, Function.update_self, Finset.sdiff_sdiff_eq_self (hsub φ hφ),
      Function.update_eq_self]

/-- The Möbius coefficient is at most `2 ^ |U|` times a bound of the observable. -/
theorem abs_starCoeff_le {F : Setoid T → ℝ} {c : ℝ} (hF : ∀ π, |F π| ≤ c) (U : H → Finset T) :
    |starCoeff F U| ≤ 2 ^ armCount U * c := by
  have hcard : (Fintype.piFinset fun h => (U h).powerset).card = 2 ^ armCount U := by
    simp only [Fintype.card_piFinset, Finset.card_powerset, armCount, Finset.prod_pow_eq_pow_sum]
  calc |starCoeff F U|
      ≤ ∑ φ ∈ Fintype.piFinset fun h => (U h).powerset,
          |(∏ h, (-1 : ℝ) ^ ((U h).card - (φ h).card)) * F (hubPartition φ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ φ ∈ Fintype.piFinset fun h => (U h).powerset, c :=
        Finset.sum_le_sum fun φ _ => by
          rw [abs_mul, Finset.abs_prod]
          simp only [abs_pow, abs_neg, abs_one, one_pow, Finset.prod_const_one, one_mul]
          exact hF _
    _ = 2 ^ armCount U * c := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        push_cast
        ring

/-- If `F` vanishes on the partitions of fewer than `m` arms, the coefficients of fewer than `m`
arms vanish. -/
theorem starCoeff_eq_zero_of_armCount_lt {F : Setoid T → ℝ} {m : ℕ}
    (hF : ∀ φ : H → Finset T, armCount φ < m → F (hubPartition φ) = 0) {U : H → Finset T}
    (hU : armCount U < m) : starCoeff F U = 0 := by
  unfold starCoeff
  refine Finset.sum_eq_zero fun φ hφ => ?_
  have hle : armCount φ ≤ armCount U :=
    Finset.sum_le_sum fun h _ =>
      Finset.card_le_card (Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hφ h))
  rw [hF φ (lt_of_le_of_lt hle hU), mul_zero]

/-- If `F` vanishes on the partitions of fewer than `m` arms, the coefficient of `m` arms is the
value of `F`. -/
theorem starCoeff_eq_of_armCount_eq {F : Setoid T → ℝ} {m : ℕ}
    (hF : ∀ φ : H → Finset T, armCount φ < m → F (hubPartition φ) = 0) {U : H → Finset T}
    (hU : armCount U = m) : starCoeff F U = F (hubPartition U) := by
  unfold starCoeff
  rw [Finset.sum_eq_single U]
  · simp only [Nat.sub_self, pow_zero, Finset.prod_const_one, one_mul]
  · intro φ hφ hne
    have hsub : ∀ h', φ h' ⊆ U h' := fun h' =>
      Finset.mem_powerset.1 (Fintype.mem_piFinset.1 hφ h')
    have hlt : armCount φ < armCount U := by
      obtain ⟨h₁, hh₁⟩ : ∃ h', φ h' ≠ U h' := by
        by_contra hc
        exact hne (funext fun h' => by_contra fun h'' => hc ⟨h', h''⟩)
      unfold armCount
      exact Finset.sum_lt_sum (fun h' _ => Finset.card_le_card (hsub h'))
        ⟨h₁, Finset.mem_univ _, Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨hsub h₁, hh₁⟩)⟩
    rw [hF φ (lt_of_lt_of_eq hlt hU), mul_zero]
  · intro hU'
    exact absurd (Fintype.mem_piFinset.2 fun h' => Finset.mem_powerset.2 Finset.Subset.rfl) hU'

end Coefficients

/-! ### The tail of the expansion -/

section Tail

variable {T H : Type*} [Fintype T] [Fintype H]

/-- The moment `M_B = ∑_h ∏_{i ∈ B} a h i` of the slopes on the set `B`. -/
noncomputable def slopeMoment (a : H → T → ℝ) (B : Finset T) : ℝ :=
  ∑ h, ∏ i ∈ B, a h i

/-- The weight `Γ = ∑_h ∑_{|X| ≥ 2} 2 ^ |X| ∏_{i ∈ X} a h i` of the tail of the expansion. -/
noncomputable def slopeGamma (a : H → T → ℝ) : ℝ :=
  ∑ h, ∑ X ∈ univ.filter (fun X : Finset T => 2 ≤ X.card), 2 ^ X.card * ∏ i ∈ X, a h i

/-- The coefficient of `t ^ j` in the expansion of the mean of `F` at the arm probabilities
`t * a h i`. -/
noncomputable def armCoeff [DecidableEq H] (a : H → T → ℝ) (F : Setoid T → ℝ) (j : ℕ) : ℝ :=
  ∑ U ∈ univ.filter (fun U : H → Finset T => armCount U = j),
    (∏ h, ∏ i ∈ U h, a h i) * starCoeff F U

omit [Fintype T] in
/-- The arm product at the scaled slopes is `t ^ |U|` times the slope product. -/
private theorem prod_arm_mul (t : ℝ) (a : H → T → ℝ) (U : H → Finset T) :
    ∏ h, ∏ i ∈ U h, t * a h i = t ^ armCount U * ∏ h, ∏ i ∈ U h, a h i := by
  simp only [Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum, armCount]

omit [Fintype T] in
/-- A family of at least `l` arms contributes at most `c t ^ l ∏ h, 2 ^ |U h| ∏ i ∈ U h, a h i`. -/
private theorem abs_arm_term_le [DecidableEq H] {F : Setoid T → ℝ} {c : ℝ}
    (hF : ∀ π, |F π| ≤ c) (a : H → T → ℝ) (ha : ∀ h i, 0 ≤ a h i) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {l : ℕ} {U : H → Finset T} (hl : l ≤ armCount U) :
    |t ^ armCount U * ((∏ h, ∏ i ∈ U h, a h i) * starCoeff F U)| ≤
      c * t ^ l * ∏ h, (2 ^ (U h).card * ∏ i ∈ U h, a h i) := by
  have hP : 0 ≤ ∏ h, ∏ i ∈ U h, a h i := prod_nonneg fun h _ => prod_nonneg fun i _ => ha h i
  have hK : ∏ h, (2 ^ (U h).card * ∏ i ∈ U h, a h i) =
      2 ^ armCount U * ∏ h, ∏ i ∈ U h, a h i := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, armCount]
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 _), abs_mul, abs_of_nonneg hP, hK]
  calc t ^ armCount U * ((∏ h, ∏ i ∈ U h, a h i) * |starCoeff F U|)
      ≤ t ^ l * ((∏ h, ∏ i ∈ U h, a h i) * (2 ^ armCount U * c)) :=
        mul_le_mul (pow_le_pow_of_le_one ht0 ht1 hl)
          (mul_le_mul_of_nonneg_left (abs_starCoeff_le hF U) hP)
          (mul_nonneg hP (abs_nonneg _)) (pow_nonneg ht0 _)
    _ = c * t ^ l * (2 ^ armCount U * ∏ h, ∏ i ∈ U h, a h i) := by ring

/-- The factor of one star in the tail: the sum over the arm sets of cardinality other than one is
at most `exp` of the tail weight `Γ`. -/
private theorem prod_factor_le_exp (a : H → T → ℝ) (ha : ∀ h i, 0 ≤ a h i) :
    ∏ h, ∑ X ∈ univ.filter (fun X : Finset T => X.card ≠ 1), 2 ^ X.card * ∏ i ∈ X, a h i ≤
      Real.exp (slopeGamma a) := by
  classical
  have hset : univ.filter (fun X : Finset T => X.card ≠ 1) =
      insert ∅ (univ.filter (fun X : Finset T => 2 ≤ X.card)) := by
    ext X
    by_cases h0 : X = ∅
    · simp [h0]
    · have := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 h0)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, h0,
        false_or]
      omega
  have hfilt : ∀ h, ∑ X ∈ univ.filter (fun X : Finset T => X.card ≠ 1),
      2 ^ X.card * ∏ i ∈ X, a h i =
      1 + ∑ X ∈ univ.filter (fun X : Finset T => 2 ≤ X.card), 2 ^ X.card * ∏ i ∈ X, a h i := by
    intro h
    have hn : (∅ : Finset T) ∉ univ.filter (fun X : Finset T => 2 ≤ X.card) := by simp
    rw [hset, Finset.sum_insert hn, Finset.card_empty, pow_zero, Finset.prod_empty, one_mul]
  have hnn : ∀ h, 0 ≤ ∑ X ∈ univ.filter (fun X : Finset T => 2 ≤ X.card),
      2 ^ X.card * ∏ i ∈ X, a h i := fun h =>
    sum_nonneg fun X _ => mul_nonneg (pow_nonneg zero_le_two _) (prod_nonneg fun i _ => ha h i)
  rw [slopeGamma, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun h _ => ?_) (fun h _ => ?_)
  · rw [hfilt h]
    linarith [hnn h]
  · rw [hfilt h, add_comm]
    exact Real.add_one_le_exp _

/-- **The expansion up to `l` arms.** At the arm probabilities `t * a h i` with `0 ≤ t ≤ 1`, the
mean of an observable bounded by `c` is its expansion up to order `l - 1` in `t`, up to
`c t ^ l exp Γ`. -/
theorem abs_sum_starFamilyLaw_mul_sub_le [DecidableEq T] [DecidableEq H]
    (a : H → T → ℝ) (ha : ∀ h i, 0 ≤ a h i) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {F : Setoid T → ℝ} {c : ℝ} (hF : ∀ π, |F π| ≤ c) (l : ℕ) :
    |∑ π, starFamilyLaw (fun h i => t * a h i) π * F π -
        ∑ j ∈ range l, t ^ j * armCoeff a F j| ≤ c * t ^ l * Real.exp (slopeGamma a) := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hF ⊥)
  have hS : ∑ π, starFamilyLaw (fun h i => t * a h i) π * F π =
      ∑ U : H → Finset T, t ^ armCount U * ((∏ h, ∏ i ∈ U h, a h i) * starCoeff F U) := by
    rw [sum_starFamilyLaw_mul_eq]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp only [prod_arm_mul]
    ring
  have hP : ∑ j ∈ range l, t ^ j * armCoeff a F j =
      ∑ U ∈ univ.filter (fun U : H → Finset T => armCount U < l),
        t ^ armCount U * ((∏ h, ∏ i ∈ U h, a h i) * starCoeff F U) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := univ.filter (fun U : H → Finset T => armCount U < l))
      (t := range l) (g := armCount)
      (fun U hU => Finset.mem_range.2 (Finset.mem_filter.1 hU).2)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjl : j < l := Finset.mem_range.1 hj
    have hfil : (univ.filter (fun U : H → Finset T => armCount U < l)).filter
        (fun U => armCount U = j) = univ.filter (fun U : H → Finset T => armCount U = j) := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [armCoeff, Finset.mul_sum, hfil]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [(Finset.mem_filter.1 hU).2]
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (H → Finset T))
    (fun U : H → Finset T => armCount U < l)
    (fun U => t ^ armCount U * ((∏ h, ∏ i ∈ U h, a h i) * starCoeff F U))
  rw [hS, hP, ← hsplit, add_sub_cancel_left]
  have hsub : (univ.filter (fun U : H → Finset T => ¬ armCount U < l)).filter
      (fun U => ∀ h, (U h).card ≠ 1) ⊆
      Fintype.piFinset (fun _ : H => univ.filter (fun X : Finset T => X.card ≠ 1)) := by
    intro U hU
    rw [Fintype.mem_piFinset]
    intro h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hU).2 h⟩
  have hK : ∑ U ∈ Fintype.piFinset (fun _ : H => univ.filter (fun X : Finset T => X.card ≠ 1)),
      ∏ h, (2 ^ (U h).card * ∏ i ∈ U h, a h i) =
      ∏ h, ∑ X ∈ univ.filter (fun X : Finset T => X.card ≠ 1), 2 ^ X.card * ∏ i ∈ X, a h i :=
    (Finset.prod_univ_sum (fun _ : H => univ.filter (fun X : Finset T => X.card ≠ 1))
      (fun h X => 2 ^ X.card * ∏ i ∈ X, a h i)).symm
  have hKnn : ∀ U : H → Finset T, 0 ≤ ∏ h, (2 ^ (U h).card * ∏ i ∈ U h, a h i) := fun U =>
    prod_nonneg fun h _ => mul_nonneg (pow_nonneg zero_le_two _) (prod_nonneg fun i _ => ha h i)
  calc |∑ U ∈ univ.filter (fun U : H → Finset T => ¬ armCount U < l),
          t ^ armCount U * ((∏ h, ∏ i ∈ U h, a h i) * starCoeff F U)|
      ≤ ∑ U ∈ univ.filter (fun U : H → Finset T => ¬ armCount U < l),
          |t ^ armCount U * ((∏ h, ∏ i ∈ U h, a h i) * starCoeff F U)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ U ∈ (univ.filter (fun U : H → Finset T => ¬ armCount U < l)).filter
          (fun U => ∀ h, (U h).card ≠ 1),
          |t ^ armCount U * ((∏ h, ∏ i ∈ U h, a h i) * starCoeff F U)| := by
        refine (Finset.sum_filter_of_ne fun U _ hne => ?_).symm
        by_contra hP'
        obtain ⟨h, hh⟩ := not_forall.1 hP'
        exact hne (by simp [starCoeff_eq_zero_of_card_eq_one F (not_not.1 hh)])
    _ ≤ ∑ U ∈ (univ.filter (fun U : H → Finset T => ¬ armCount U < l)).filter
          (fun U => ∀ h, (U h).card ≠ 1),
          c * t ^ l * ∏ h, (2 ^ (U h).card * ∏ i ∈ U h, a h i) :=
        Finset.sum_le_sum fun U hU => abs_arm_term_le hF a ha ht0 ht1
          (not_lt.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hU).1).2)
    _ ≤ ∑ U ∈ Fintype.piFinset (fun _ : H => univ.filter (fun X : Finset T => X.card ≠ 1)),
          c * t ^ l * ∏ h, (2 ^ (U h).card * ∏ i ∈ U h, a h i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun U _ _ =>
          mul_nonneg (mul_nonneg hc (pow_nonneg ht0 _)) (hKnn U)
    _ = c * t ^ l * ∏ h, ∑ X ∈ univ.filter (fun X : Finset T => X.card ≠ 1),
          2 ^ X.card * ∏ i ∈ X, a h i := by
        rw [← Finset.mul_sum, hK]
    _ ≤ c * t ^ l * Real.exp (slopeGamma a) :=
        mul_le_mul_of_nonneg_left (prod_factor_le_exp a ha) (mul_nonneg hc (pow_nonneg ht0 _))

end Tail

end Percolation
