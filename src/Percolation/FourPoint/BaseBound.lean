/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ZeroCovariance
public import Percolation.FourPoint.CommonPivotal
public import Percolation.Network.Stage

/-!
# The random-edge base bound `v ≤ 2 ^ (m - 1) ε`

Outline: `GUIDE.md` §9.4. Source: the random-edge base bound in the folding reduction of
four-terminal covariance maximizers (proof of the folding reduction, item 2).

Let `A` and `B` be two events of a Bernoulli cube and `D = (D₁, D₂)` two independent copies
(`Colouring`, `pairWeight`).

* `bernCov_eq_sum_pairWeight`: the **two-copy formula**
  `Cov(1_A, 1_B) = ½ E[(1_A(D₁) - 1_A(D₂)) (1_B(D₁) - 1_B(D₂))]`, for all real biases.
* `HasCommonPivotal A B L U`: some coordinate free in the interval `[L, U]` can be pivotal for `A`
  and can be pivotal for `B` at words of the interval.
* `foldSwap B D` exchanges the colours (`Network.swapOn`) on the coordinates where the copies differ
  and `B` can be pivotal in `[D₁ ⊓ D₂, D₁ ⊔ D₂]`. It is an involution that keeps the weight, and
  when the interval has no common pivotal coordinate it changes the sign of the product above,
  because an event does not change along coordinates where it is nowhere pivotal in the interval
  (`mem_iff_mem_of_not_isPivotal`). Hence `two_mul_bernCov_le_sum_pairWeight`: twice the covariance
  is at most the probability, under two copies, of a common pivotal coordinate.
* `sum_pairWeight_interval_le`: the probability, under two copies, that the interval
  `[D₁ ⊓ D₂, D₁ ⊔ D₂]` meets an event `X` is at most `2 ^ m P(X)`, where `m` is the number of
  random coordinates, since a word lies in the interval with probability `r (2 - r) ≤ 2 r` at a
  random coordinate and `r` at a deterministic one.

For the connection events of a bond network, a common pivotal edge of an interval forces a crossing
in the interval (`Network.IsBond.exists_isCrossing_of_isPivotal_between`), which gives
`Network.IsBond.two_mul_bernCov_le_two_pow_mul`, `2 v ≤ 2 ^ m ε`, and
`Network.IsBond.bernCov_le_two_pow_sub_one_mul`, `v ≤ 2 ^ (m - 1) ε`. For `m ≥ 6` the bound
`v ≤ (1 + m + m ^ 2 / 2) ε` of `Network.bernCov_le_of_card_randomEdges_le` is better.
-/

@[expose] public section

open BernoulliCube Finset

namespace Percolation

open Network

section Cube

variable {ι : Type*} [DecidableEq ι]

/-! ### The two-copy formula -/

/-- **Two-copy formula**: the covariance of `f` and `g` is half the mean of
`(f D₁ - f D₂) (g D₁ - g D₂)` under two independent copies `D₁`, `D₂`. It holds for all real
biases. -/
theorem bernCov_eq_sum_pairWeight [Fintype ι] (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    bernCov p f g =
      (∑ D : Colouring ι, pairWeight p D * ((f D.1 - f D.2) * (g D.1 - g D.2))) / 2 := by
  have h1 := sum_pairWeight_fst p (fun x => f x * g x)
  have h2 := sum_pairWeight_snd p (fun x => f x * g x)
  have h3 : ∑ D : Colouring ι, pairWeight p D * (f D.2 * g D.1) =
      bernExp p g * bernExp p f := by
    rw [← sum_pairWeight_mul p g f]
    exact sum_congr rfl fun D _ => by ring
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [h1, sum_pairWeight_mul p f g, h3, h2, bernCov]
  ring

/-! ### Events on an interval -/

/-- Some coordinate free in the interval `[L, U]` (that is, `L i = false` and `U i = true`) can be
pivotal for `A` and can be pivotal for `B`, at words of the interval. -/
def HasCommonPivotal (A B : Set (ι → Bool)) (L U : ι → Bool) : Prop :=
  ∃ i, L i = false ∧ U i = true ∧ (∃ x, L ≤ x ∧ x ≤ U ∧ IsPivotal A i x) ∧
    ∃ x, L ≤ x ∧ x ≤ U ∧ IsPivotal B i x

/-! ### The fold -/

variable [Fintype ι]

open Classical in
/-- **The fold** along `B`: exchange the colours on the coordinates where the two copies differ and
where `B` can be pivotal at a word of the interval `[D₁ ⊓ D₂, D₁ ⊔ D₂]`. -/
noncomputable def foldSwap (B : Set (ι → Bool)) (D : Colouring ι) : Colouring ι :=
  swapOn {i | D.1 i ≠ D.2 i ∧ ∃ z, D.1 ⊓ D.2 ≤ z ∧ z ≤ D.1 ⊔ D.2 ∧ IsPivotal B i z} D

/-- The fold keeps the coordinates where the copies agree. -/
theorem foldSwap_fst_inf_snd (B : Set (ι → Bool)) (D : Colouring ι) :
    (foldSwap B D).1 ⊓ (foldSwap B D).2 = D.1 ⊓ D.2 :=
  swapOn_fst_inf_snd _ D

/-- The fold keeps the coordinates where one of the copies is `true`. -/
theorem foldSwap_fst_sup_snd (B : Set (ι → Bool)) (D : Colouring ι) :
    (foldSwap B D).1 ⊔ (foldSwap B D).2 = D.1 ⊔ D.2 :=
  swapOn_fst_sup_snd _ D

omit [Fintype ι] in
/-- An operation that exchanges colourings along a Finset-valued rule `F` is an involution when
`F` is unchanged by the operation. -/
private theorem involutive_of_swap_set (F : Colouring ι → Finset ι) (f : Colouring ι → Colouring ι)
    (hf : ∀ E, f E = swapOn (F E) E) (hF : ∀ E, F (f E) = F E) : Function.Involutive f := by
  intro D
  rw [hf (f D), hF D, hf D]
  exact swapOn_swapOn _ _

/-- The two colours of the fold differ at a coordinate exactly when the original copies do. -/
private theorem foldSwap_fst_eq_snd_iff (B : Set (ι → Bool)) (D : Colouring ι) (i : ι) :
    (foldSwap B D).1 i = (foldSwap B D).2 i ↔ D.1 i = D.2 i := by
  simp only [foldSwap, swapOn_fst_apply, swapOn_snd_apply]
  split_ifs
  exacts [eq_comm, Iff.rfl]

/-- The fold is an involution. -/
theorem foldSwap_involutive (B : Set (ι → Bool)) : Function.Involutive (foldSwap B) := by
  refine involutive_of_swap_set _ (foldSwap B) (fun E => rfl) (fun E => ?_)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, foldSwap_fst_eq_snd_iff,
    foldSwap_fst_inf_snd, foldSwap_fst_sup_snd]

/-- The fold keeps the weight of two independent copies. -/
@[simp]
theorem pairWeight_foldSwap (p : ι → ℝ) (B : Set (ι → Bool)) (D : Colouring ι) :
    pairWeight p (foldSwap B D) = pairWeight p D :=
  pairWeight_swapOn p _ D

/-- Two distinct Booleans have meet `false` and join `true`. -/
private theorem bool_inf_sup_of_ne {a b : Bool} (h : a ≠ b) : a ⊓ b = false ∧ a ⊔ b = true := by
  revert h; cases a <;> cases b <;> decide

open Classical in
/-- The first colour of the fold: it is exchanged exactly at the coordinates `i` where the copies
differ and `B` is pivotal at a word of the interval. -/
private theorem foldSwap_fst_apply_eq (B : Set (ι → Bool)) (D : Colouring ι) (i : ι) :
    (foldSwap B D).1 i = if D.1 i ≠ D.2 i ∧ ∃ z, D.1 ⊓ D.2 ≤ z ∧ z ≤ D.1 ⊔ D.2 ∧
        IsPivotal B i z then D.2 i else D.1 i := by
  unfold foldSwap
  rw [swapOn_fst_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
/-- The second colour of the fold: it is exchanged exactly where the first one is. -/
private theorem foldSwap_snd_apply_eq (B : Set (ι → Bool)) (D : Colouring ι) (i : ι) :
    (foldSwap B D).2 i = if D.1 i ≠ D.2 i ∧ ∃ z, D.1 ⊓ D.2 ≤ z ∧ z ≤ D.1 ⊔ D.2 ∧
        IsPivotal B i z then D.1 i else D.2 i := by
  unfold foldSwap
  rw [swapOn_snd_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype ι] in
/-- A coordinate where the copies differ and the fold does not exchange them is nowhere pivotal
for `B` in the interval: a common pivotal coordinate for `A` and `B` is excluded by `h`. -/
private theorem false_of_pivotal_fold {A B : Set (ι → Bool)} {D : Colouring ι}
    (h : ¬HasCommonPivotal A B (D.1 ⊓ D.2) (D.1 ⊔ D.2)) {i : ι} {z : ι → Bool}
    (hLz : D.1 ⊓ D.2 ≤ z) (hzU : z ≤ D.1 ⊔ D.2) (hpiv : IsPivotal A i z)
    (hQ : D.1 i ≠ D.2 i ∧ ∃ z', D.1 ⊓ D.2 ≤ z' ∧ z' ≤ D.1 ⊔ D.2 ∧ IsPivotal B i z') : False := by
  obtain ⟨hne, z', hLz', hzU', hpivB⟩ := hQ
  obtain ⟨hi₀, hi₁⟩ := bool_inf_sup_of_ne hne
  exact h ⟨i, hi₀, hi₁, ⟨z, hLz, hzU, hpiv⟩, z', hLz', hzU', hpivB⟩

/-- Without a common pivotal coordinate in `[D₁ ⊓ D₂, D₁ ⊔ D₂]`, the fold along `B` keeps the
values of `A` on the two copies and exchanges the values of `B`. -/
theorem foldSwap_mem_iff {A B : Set (ι → Bool)} {D : Colouring ι}
    (h : ¬HasCommonPivotal A B (D.1 ⊓ D.2) (D.1 ⊔ D.2)) :
    ((foldSwap B D).1 ∈ A ↔ D.1 ∈ A) ∧ ((foldSwap B D).2 ∈ A ↔ D.2 ∈ A) ∧
      ((foldSwap B D).1 ∈ B ↔ D.2 ∈ B) ∧ ((foldSwap B D).2 ∈ B ↔ D.1 ∈ B) := by
  have hL1 : D.1 ⊓ D.2 ≤ (foldSwap B D).1 := (foldSwap_fst_inf_snd B D).ge.trans inf_le_left
  have hL2 : D.1 ⊓ D.2 ≤ (foldSwap B D).2 := (foldSwap_fst_inf_snd B D).ge.trans inf_le_right
  have hU1 : (foldSwap B D).1 ≤ D.1 ⊔ D.2 := le_sup_left.trans (foldSwap_fst_sup_snd B D).le
  have hU2 : (foldSwap B D).2 ≤ D.1 ⊔ D.2 := le_sup_right.trans (foldSwap_fst_sup_snd B D).le
  refine ⟨mem_iff_mem_of_not_isPivotal hL1 hU1 inf_le_left le_sup_left ?_,
    mem_iff_mem_of_not_isPivotal hL2 hU2 inf_le_right le_sup_right ?_,
    mem_iff_mem_of_not_isPivotal hL1 hU1 inf_le_right le_sup_right ?_,
    mem_iff_mem_of_not_isPivotal hL2 hU2 inf_le_left le_sup_left ?_⟩
  · intro i hi z hLz hzU hpiv
    rw [foldSwap_fst_apply_eq] at hi
    split_ifs at hi with hq
    exacts [false_of_pivotal_fold h hLz hzU hpiv hq, absurd rfl hi]
  · intro i hi z hLz hzU hpiv
    rw [foldSwap_snd_apply_eq] at hi
    split_ifs at hi with hq
    exacts [false_of_pivotal_fold h hLz hzU hpiv hq, absurd rfl hi]
  · intro i hi z hLz hzU hpiv
    rw [foldSwap_fst_apply_eq] at hi
    split_ifs at hi with hq
    exacts [absurd rfl hi, hq ⟨hi, z, hLz, hzU, hpiv⟩]
  · intro i hi z hLz hzU hpiv
    rw [foldSwap_snd_apply_eq] at hi
    split_ifs at hi with hq
    exacts [absurd rfl hi, hq ⟨fun e => hi e.symm, z, hLz, hzU, hpiv⟩]

open Classical in
/-- **Cancellation**: the colourings whose interval `[D₁ ⊓ D₂, D₁ ⊔ D₂]` has no common pivotal
coordinate contribute nothing to the two-copy formula. -/
theorem sum_pairWeight_eq_zero_of_not_hasCommonPivotal (p : ι → ℝ) (A B : Set (ι → Bool)) :
    ∑ D : Colouring ι, pairWeight p D *
        (if HasCommonPivotal A B (D.1 ⊓ D.2) (D.1 ⊔ D.2) then 0 else
          (A.indicator 1 D.1 - A.indicator 1 D.2) * (B.indicator 1 D.1 - B.indicator 1 D.2)) =
      0 := by
  set F : Colouring ι → ℝ := fun D => pairWeight p D *
    (if HasCommonPivotal A B (D.1 ⊓ D.2) (D.1 ⊔ D.2) then 0 else
      (A.indicator 1 D.1 - A.indicator 1 D.2) * (B.indicator 1 D.1 - B.indicator 1 D.2))
  have key : ∀ D, F D + F (foldSwap B D) = 0 := fun D => by
    simp only [F, foldSwap_fst_inf_snd, foldSwap_fst_sup_snd, pairWeight_foldSwap]
    by_cases h : HasCommonPivotal A B (D.1 ⊓ D.2) (D.1 ⊔ D.2)
    · simp only [h, ↓reduceIte, mul_zero, add_zero]
    · obtain ⟨a1, a2, b1, b2⟩ := foldSwap_mem_iff h
      simp only [h, ↓reduceIte, Set.indicator_apply, Pi.one_apply, a1, a2, b1, b2]
      ring
  exact sum_ninvolution (foldSwap B) key
    (fun D hD heq => hD (by linarith [heq ▸ key D])) (fun _ => mem_univ _)
    (foldSwap_involutive B)

omit [DecidableEq ι] [Fintype ι] in
open Classical in
/-- A product of two centred indicators of two words is at most `1`. -/
private theorem indicator_sub_mul_sub_le_one (A B : Set (ι → Bool)) (x y : ι → Bool) :
    (A.indicator (1 : (ι → Bool) → ℝ) x - A.indicator 1 y) *
      (B.indicator (1 : (ι → Bool) → ℝ) x - B.indicator 1 y) ≤ 1 := by
  simp only [Set.indicator_apply, Pi.one_apply]
  split_ifs <;> norm_num

open Classical in
/-- **The covariance is carried by common pivotal coordinates**: twice the covariance of two
events is at most the probability, under two independent copies `D₁`, `D₂`, that some coordinate
where the copies differ can be pivotal for both events in the interval `[D₁ ⊓ D₂, D₁ ⊔ D₂]`. -/
theorem two_mul_bernCov_le_sum_pairWeight {p : ι → ℝ} (hp : IsBias p) (A B : Set (ι → Bool)) :
    2 * bernCov p (A.indicator 1) (B.indicator 1) ≤
      ∑ D : Colouring ι, pairWeight p D *
        if HasCommonPivotal A B (D.1 ⊓ D.2) (D.1 ⊔ D.2) then 1 else 0 := by
  rw [bernCov_eq_sum_pairWeight, mul_div_cancel₀ _ two_ne_zero]
  set c : Colouring ι → Prop := fun D => HasCommonPivotal A B (D.1 ⊓ D.2) (D.1 ⊔ D.2)
  set h : Colouring ι → ℝ := fun D =>
    (A.indicator 1 D.1 - A.indicator 1 D.2) * (B.indicator 1 D.1 - B.indicator 1 D.2)
  have h0 : ∑ D, pairWeight p D * (if c D then 0 else h D) = 0 :=
    sum_pairWeight_eq_zero_of_not_hasCommonPivotal p A B
  calc ∑ D, pairWeight p D * h D
      = ∑ D, (pairWeight p D * (if c D then h D else 0) +
          pairWeight p D * (if c D then 0 else h D)) :=
        sum_congr rfl fun D _ => by split_ifs <;> ring
    _ ≤ ∑ D, pairWeight p D * if c D then 1 else 0 := by
      rw [sum_add_distrib, h0, add_zero]
      refine sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (bernWeight_nonneg hp _) (bernWeight_nonneg hp _))
      split_ifs
      exacts [indicator_sub_mul_sub_le_one A B D.1 D.2, le_rfl]

/-! ### Two copies around a word -/

/-- One coordinate: the two-copy sum of the indicator that the value `c` is one of the two colours
is `r (2 - r)`, where `r` is the probability of `c`. -/
private theorem sum_pair_factor (q : ℝ) (c : Bool) :
    ∑ b : Bool × Bool, (if b.1 then q else 1 - q) * (if b.2 then q else 1 - q) *
        (if c = b.1 ∨ c = b.2 then 1 else 0) =
      (if c then q else 1 - q) * (2 - (if c then q else 1 - q)) := by
  cases c <;> simp [Fintype.sum_prod_type] <;> ring

open Classical in
/-- The probability, under two independent copies, that the word `ω` lies between their minimum
and their maximum is the product over the coordinates of `r (2 - r)`, where `r` is the
probability of the value `ω i`. -/
theorem sum_pairWeight_mem_interval (p : ι → ℝ) (ω : ι → Bool) :
    ∑ D : Colouring ι, pairWeight p D * (if D.1 ⊓ D.2 ≤ ω ∧ ω ≤ D.1 ⊔ D.2 then 1 else 0) =
      ∏ i, (if ω i then p i else 1 - p i) * (2 - if ω i then p i else 1 - p i) := by
  have hb : ∀ a b c : Bool, (a ⊓ b ≤ c ∧ c ≤ a ⊔ b) ↔ (c = a ∨ c = b) := by decide
  have hiff : ∀ D : Colouring ι, (D.1 ⊓ D.2 ≤ ω ∧ ω ≤ D.1 ⊔ D.2) ↔
      ∀ i, ω i = D.1 i ∨ ω i = D.2 i := by
    intro D
    simp only [Pi.le_def, Pi.inf_apply, Pi.sup_apply, ← forall_and, hb]
  have hsummand : ∀ D : Colouring ι, pairWeight p D *
      (if D.1 ⊓ D.2 ≤ ω ∧ ω ≤ D.1 ⊔ D.2 then 1 else 0) =
      ∏ i, (if D.1 i then p i else 1 - p i) * (if D.2 i then p i else 1 - p i) *
        (if ω i = D.1 i ∨ ω i = D.2 i then 1 else 0) := by
    intro D
    have hind : (if D.1 ⊓ D.2 ≤ ω ∧ ω ≤ D.1 ⊔ D.2 then (1 : ℝ) else 0) =
        ∏ i, (if ω i = D.1 i ∨ ω i = D.2 i then 1 else 0) := by
      by_cases h : D.1 ⊓ D.2 ≤ ω ∧ ω ≤ D.1 ⊔ D.2
      · rw [ite_eq_left h, Finset.prod_eq_one fun i _ => ite_eq_left ((hiff D).1 h i)]
      · obtain ⟨i, hi⟩ := not_forall.1 fun hh => h ((hiff D).2 hh)
        rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
    rw [hind, pairWeight, bernWeight, bernWeight, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
  refine (Finset.sum_congr rfl fun D _ => hsummand D).trans ?_
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow ι (fun _ => Bool) (fun _ => Bool))]
  refine Eq.trans (Fintype.prod_sum (fun i (b : Bool × Bool) =>
    (if b.1 then p i else 1 - p i) * (if b.2 then p i else 1 - p i) *
      (if ω i = b.1 ∨ ω i = b.2 then (1 : ℝ) else 0))).symm ?_
  exact Finset.prod_congr rfl fun i _ => sum_pair_factor (p i) (ω i)

omit [DecidableEq ι] in
/-- The product of `r (2 - r)` over the coordinates is at most `2 ^ m` times the weight of `ω`,
where `m` is the number of random coordinates. -/
theorem prod_mul_two_sub_le {p : ι → ℝ} (hp : IsBias p) (ω : ι → Bool) :
    ∏ i, (if ω i then p i else 1 - p i) * (2 - if ω i then p i else 1 - p i) ≤
      2 ^ (randomEdges p).card * bernWeight p ω := by
  classical
  have hr : ∀ i, 0 ≤ (if ω i then p i else 1 - p i) ∧
      (if ω i then p i else 1 - p i) ≤ 1 := by
    intro i
    obtain ⟨h0, h1⟩ := hp i
    by_cases hω : ω i <;> simp [hω, h0, h1]
  have h2 : ∏ i, (if i ∈ randomEdges p then (2 : ℝ) else 1) = 2 ^ (randomEdges p).card := by
    simp only [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [bernWeight, ← h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hr i).1 (by linarith [(hr i).2]))
    fun i _ => ?_
  by_cases hi : i ∈ randomEdges p
  · rw [ite_eq_left hi]
    nlinarith [mul_self_nonneg (if ω i then p i else 1 - p i)]
  · have hp01 : p i = 0 ∨ p i = 1 := by
      simpa only [mem_randomEdges, not_and_or, not_not] using hi
    have hr01 : (if ω i then p i else 1 - p i) = 0 ∨ (if ω i then p i else 1 - p i) = 1 := by
      rcases hp01 with h | h <;> by_cases hω : ω i <;> simp [h, hω]
    rw [ite_eq_right hi, one_mul]
    rcases hr01 with h | h <;> norm_num [h]

open Classical in
/-- **Union bound around an event**: the probability, under two independent copies, that some word
of `X` lies between their minimum and their maximum is at most `2 ^ m P(X)`, where `m` is the
number of random coordinates. -/
theorem sum_pairWeight_interval_le {p : ι → ℝ} (hp : IsBias p) (X : Set (ι → Bool)) :
    ∑ D : Colouring ι, pairWeight p D *
        (if ∃ ω ∈ X, D.1 ⊓ D.2 ≤ ω ∧ ω ≤ D.1 ⊔ D.2 then 1 else 0) ≤
      2 ^ (randomEdges p).card * bernProb p X := by
  have hpw : ∀ D : Colouring ι, 0 ≤ pairWeight p D := fun D =>
    mul_nonneg (bernWeight_nonneg hp _) (bernWeight_nonneg hp _)
  have hnn : ∀ (D : Colouring ι) (ω : ι → Bool), 0 ≤ X.indicator 1 ω *
      (if D.1 ⊓ D.2 ≤ ω ∧ ω ≤ D.1 ⊔ D.2 then (1 : ℝ) else 0) := fun D ω =>
    mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) ω) (by split_ifs <;> norm_num)
  -- an event meeting the interval is dominated by the sum over its words in the interval
  have hind : ∀ D : Colouring ι,
      (if ∃ ω ∈ X, D.1 ⊓ D.2 ≤ ω ∧ ω ≤ D.1 ⊔ D.2 then (1 : ℝ) else 0) ≤
        ∑ ω, X.indicator 1 ω * (if D.1 ⊓ D.2 ≤ ω ∧ ω ≤ D.1 ⊔ D.2 then (1 : ℝ) else 0) := by
    intro D
    split_ifs with h
    · obtain ⟨ω, hX, hQ⟩ := h
      refine le_trans (le_of_eq ?_)
        (Finset.single_le_sum (fun ω _ => hnn D ω) (Finset.mem_univ ω))
      simp [Set.indicator_of_mem hX, hQ]
    · exact Finset.sum_nonneg fun ω _ => hnn D ω
  calc ∑ D : Colouring ι,
        pairWeight p D * (if ∃ ω ∈ X, D.1 ⊓ D.2 ≤ ω ∧ ω ≤ D.1 ⊔ D.2 then 1 else 0)
      ≤ ∑ D : Colouring ι, pairWeight p D *
          ∑ ω, X.indicator 1 ω *
            (if D.1 ⊓ D.2 ≤ ω ∧ ω ≤ D.1 ⊔ D.2 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hind D) (hpw D)
    _ = ∑ ω, X.indicator 1 ω * ∑ D : Colouring ι,
          pairWeight p D *
            (if D.1 ⊓ D.2 ≤ ω ∧ ω ≤ D.1 ⊔ D.2 then (1 : ℝ) else 0) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun D _ => by ring
    _ ≤ ∑ ω, X.indicator 1 ω * (2 ^ (randomEdges p).card * bernWeight p ω) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
        rw [sum_pairWeight_mem_interval]
        exact prod_mul_two_sub_le hp ω
    _ = 2 ^ (randomEdges p).card * bernProb p X := by
        rw [bernProb, bernExp, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring

end Cube

/-! ### The base bound for four terminals -/

namespace Network

variable {V E : Type*} [Fintype E] [DecidableEq E] {G : Network V E}

/-- **Random-edge base bound**, `2 v ≤ 2 ^ m ε`: in bond percolation with `m` random edges, twice
the covariance of `a ∼ b` and `c ∼ d` is at most `2 ^ m` times the probability of a crossing, since
a common pivotal edge of an interval forces a crossing in the interval. -/
theorem IsBond.two_mul_bernCov_le_two_pow_mul (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (a b c d : V) :
    2 * bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      2 ^ (randomEdges p).card * bernProb p {ω | IsCrossing (G.conn ω) a b c d} := by
  classical
  refine (two_mul_bernCov_le_sum_pairWeight hp _ _).trans
    (le_trans (sum_le_sum fun D _ => ?_) (sum_pairWeight_interval_le hp _))
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (bernWeight_nonneg hp _) (bernWeight_nonneg hp _))
  split_ifs with hpiv hX
  · exact le_rfl
  · obtain ⟨i, hL, hU, hA, hB⟩ := hpiv
    obtain ⟨ω, h₀, h₁, hω⟩ := hG.exists_isCrossing_of_isPivotal_between a b c d hL hU hA hB
    exact absurd ⟨ω, hω, h₀, h₁⟩ hX
  · exact zero_le_one
  · exact le_rfl

/-- **Random-edge base bound**, `v ≤ 2 ^ (m - 1) ε`: in bond percolation with `m` random edges,
the covariance of `a ∼ b` and `c ∼ d` is at most `2 ^ (m - 1)` times the probability of a
crossing. -/
theorem IsBond.bernCov_le_two_pow_sub_one_mul (hG : G.IsBond) {p : E → ℝ} (hp : IsBias p)
    (a b c d : V) :
    bernCov p ({ω | G.conn ω a b}.indicator 1) ({ω | G.conn ω c d}.indicator 1) ≤
      2 ^ ((randomEdges p).card - 1) * bernProb p {ω | IsCrossing (G.conn ω) a b c d} := by
  have key := hG.two_mul_bernCov_le_two_pow_mul hp a b c d
  have hε := bernProb_nonneg hp {ω | IsCrossing (G.conn ω) a b c d}
  have hpow : (2 : ℝ) ^ (randomEdges p).card ≤ 2 * 2 ^ ((randomEdges p).card - 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ one_le_two le_tsub_add
  linarith [key.trans (mul_le_mul_of_nonneg_right hpow hε)]

end Network

end Percolation
