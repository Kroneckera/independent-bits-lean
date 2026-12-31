/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.OpenWeight
public import PosetLaws.M3.MarkedPairs.Sources
public import PosetLaws.Mk.Cubic
public import PosetLaws.Tools.Probability.ProfileCount

/-!
# Marked pairs and the law of an increasing map

Let `f` be an increasing map of independent bits into the star `M₃`, with the law `(o; x; w)` for
some biases, `H = o w - e₂` and `e₂`, `e₃` the elementary symmetric functions of the colors. Mark
the pairs of sets as in `M3/MarkedPairs/Marks`; the marks do not depend on the biases. Let `r` and
`g` be the probabilities that two independent copies of the bits form a red pair, or a green pair
(`pairProb`).

Statements in words:
* **marked pairs** (`H_le_pairProb_add`, `add_pairProb_le`): `r + g ≥ H` and
  `(o + w) H - e₃ ≥ o r + w g`;
* **the sharp bound with a remainder** (`e_three_le_top_mul_H_sub`, `e_three_le_bot_mul_H_sub`):
  `e₃ ≤ w H - (w - o) g` and `e₃ ≤ o H - (o - w) r`;
* **one equality has consequences for all biases**: if `o > w` and `e₃ = o H` for some biases in
  `(0, 1)`, then there is no red pair (`not_isRed_of_e_three_eq`), and `e₃ ≤ o H` for all biases
  (`e_three_le_bot_mul_H_of_eq`); if `w > o` and `e₃ = w H` for some biases in `(0, 1)`, then there
  is no green pair (`not_isGreen_of_e_three_eq`), and `e₃ ≤ w H` for all biases
  (`e_three_le_top_mul_H_of_eq`).

The mathematics is in *Monotone Functions of Independent Bits*, the chapter on proofs by counting.
-/

@[expose] public section

namespace PosetLaws.M3

open Finset BernoulliCube PosetLaws.Laws PosetLaws.Mk PosetLaws.Tools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Weights of pairs and triples of sets -/

/-- The probability that the sets of ones of two independent copies of the bits form a pair with the
property `R`. -/
noncomputable def pairProb (p : ι → ℝ) (R : Finset ι × Finset ι → Prop) : ℝ :=
  open scoped Classical in
  ∑ q with R q, bernWeight p (onesPoint q.1) * bernWeight p (onesPoint q.2)

/-- The probability of a pair is nonnegative. -/
theorem pairProb_nonneg {p : ι → ℝ} (hp : IsBias p) (R : Finset ι × Finset ι → Prop) :
    0 ≤ pairProb p R :=
  sum_nonneg fun _ _ => mul_nonneg (bernWeight_nonneg hp _) (bernWeight_nonneg hp _)

/-- **All pairs of a face have the same probability.** -/
theorem bernWeight_mul_eq_face (p : ι → ℝ) (q : Finset ι × Finset ι) :
    bernWeight p (onesPoint q.1) * bernWeight p (onesPoint q.2) =
      bernWeight p (onesPoint (face q).1) * bernWeight p (onesPoint (face q).2) := by
  rw [bernWeight_mul_bernWeight]
  congr 2 <;> funext i <;> simp [face, Bool.decide_and, Bool.decide_or]

/-- The weight of a triple of sets for three independent copies of the bits. -/
def tripleWeight (p : ι → ℝ) (s : Finset ι × Finset ι × Finset ι) : ℝ :=
  bernWeight p (onesPoint s.1) * bernWeight p (onesPoint s.2.1) * bernWeight p (onesPoint s.2.2)

/-- **An arrow does not change the weight**, because it does not change the profile. -/
theorem tripleWeight_eq_of_isArrow (p : ι → ℝ) {s t : Finset ι × Finset ι × Finset ι}
    (h : IsArrow s t) : tripleWeight p t = tripleWeight p s := by
  have key : ∀ s : Finset ι × Finset ι × Finset ι, tripleWeight p s =
      ∏ i, p i ^ PosetLaws.Mk.multiplicity s i *
        (1 - p i) ^ (3 - PosetLaws.Mk.multiplicity s i) := by
    intro s
    have h := prod_bernWeight_eq_profile p ![onesPoint s.1, onesPoint s.2.1, onesPoint s.2.2]
    rw [Fin.prod_univ_three] at h
    refine h.trans (prod_congr rfl fun i _ => ?_)
    have hi : tupleProfile ![onesPoint s.1, onesPoint s.2.1, onesPoint s.2.2] i =
        PosetLaws.Mk.multiplicity s i := by
      rw [tupleProfile, card_filter, Fin.sum_univ_three, PosetLaws.Mk.multiplicity]
      simp only [Matrix.cons_val, onesPoint_apply, decide_eq_true_eq]
    rw [hi, Fintype.card_fin]
  rw [key, key]
  simp only [h.multiplicity_eq]

variable {f : (ι → Bool) → Mk 3}

/-- The mean of a function of the value of `f`, as a sum over the sets of ones. -/
theorem sum_bernWeight_onesPoint_mul (p : ι → ℝ) (f : (ι → Bool) → Mk 3)
    (φ : Mk 3 → ℝ) :
    ∑ S, bernWeight p (onesPoint S) * φ (f (onesPoint S)) = ∑ a, readingLaw p f a * φ a := by
  rw [sum_readingLaw_mul]
  exact (openSetEquiv ι).symm.sum_comp fun x => bernWeight p x * φ (f x)

/-- Two independent copies: the probability that their two values have the property `Q`. -/
theorem pairProb_eq_sum (p : ι → ℝ) (f : (ι → Bool) → Mk 3)
    (Q : Mk 3 → Mk 3 → Prop) [∀ a b, Decidable (Q a b)] :
    pairProb p (fun q => Q (f (onesPoint q.1)) (f (onesPoint q.2))) =
      ∑ a : Mk 3 × Mk 3 with Q a.1 a.2, readingLaw p f a.1 * readingLaw p f a.2 := by
  calc _ = ∑ S, bernWeight p (onesPoint S) * ∑ T, bernWeight p (onesPoint T) *
          if Q (f (onesPoint S)) (f (onesPoint T)) then 1 else 0 := by
        rw [pairProb, sum_filter, Fintype.sum_prod_type]
        simp only [mul_sum, mul_ite, mul_one, mul_zero]
    _ = ∑ a, readingLaw p f a * ∑ b, readingLaw p f b * if Q a b then 1 else 0 := by
        rw [← sum_bernWeight_onesPoint_mul p f fun a => ∑ b, readingLaw p f b *
          if Q a b then 1 else 0]
        exact sum_congr rfl fun S _ => congrArg _
          (sum_bernWeight_onesPoint_mul p f fun b => if Q (f (onesPoint S)) b then 1 else 0)
    _ = _ := by
        rw [sum_filter, Fintype.sum_prod_type]
        simp only [mul_sum, mul_ite, mul_one, mul_zero]

/-- Three independent copies: the probability that their three values have the property `Q`. -/
theorem sum_tripleWeight_eq_sum (p : ι → ℝ) (f : (ι → Bool) → Mk 3)
    (Q : Mk 3 × Mk 3 × Mk 3 → Prop) [DecidablePred Q] :
    ∑ s : Finset ι × Finset ι × Finset ι
        with Q (f (onesPoint s.1), f (onesPoint s.2.1), f (onesPoint s.2.2)), tripleWeight p s =
      ∑ a with Q a, readingLaw p f a.1 * readingLaw p f a.2.1 * readingLaw p f a.2.2 := by
  have h1 := sum_bernWeight_onesPoint_mul p f
  calc _ = ∑ S, bernWeight p (onesPoint S) * ∑ T, bernWeight p (onesPoint T) *
          ∑ U, bernWeight p (onesPoint U) *
            if Q (f (onesPoint S), f (onesPoint T), f (onesPoint U)) then 1 else 0 := by
        rw [sum_filter, Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, tripleWeight, mul_sum, mul_ite, mul_one, mul_zero,
          mul_assoc]
    _ = ∑ a, readingLaw p f a * ∑ b, readingLaw p f b * ∑ c, readingLaw p f c *
          if Q (a, b, c) then 1 else 0 := by
        rw [← h1 fun a => ∑ b, readingLaw p f b * ∑ c, readingLaw p f c *
          if Q (a, b, c) then 1 else 0]
        refine sum_congr rfl fun S _ => congrArg _ ?_
        rw [← h1 fun b => ∑ c, readingLaw p f c * if Q (f (onesPoint S), b, c) then 1 else 0]
        exact sum_congr rfl fun T _ => congrArg _
          (h1 fun c => if Q (f (onesPoint S), f (onesPoint T), c) then 1 else 0)
    _ = _ := by
        rw [sum_filter, Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, mul_sum, mul_ite, mul_one, mul_zero, mul_assoc]

open scoped Classical in
/-- A pair with the property `R` and an independent third copy with the value `a`; the bijection `e`
says where in the triple the third copy and the pair stand. -/
theorem sum_tripleWeight_pair (p : ι → ℝ) (f : (ι → Bool) → Mk 3)
    (e : Finset ι × Finset ι × Finset ι ≃ Finset ι × Finset ι × Finset ι)
    (he : ∀ s, tripleWeight p s = tripleWeight p (e s)) (a : Mk 3)
    (R : Finset ι × Finset ι → Prop) :
    ∑ s with f (onesPoint (e s).1) = a ∧ R (e s).2, tripleWeight p s =
      readingLaw p f a * pairProb p R := by
  have ha : readingLaw p f a = ∑ S, bernWeight p (onesPoint S) *
      if f (onesPoint S) = a then 1 else 0 := by
    rw [sum_bernWeight_onesPoint_mul p f fun b => if b = a then 1 else 0]
    simp
  rw [sum_filter, ha, pairProb, sum_filter, sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun s => ?_
  rw [he, tripleWeight, mul_assoc]
  by_cases h1 : f (onesPoint (e s).1) = a <;> by_cases h2 : R (e s).2 <;> simp [h1, h2]

variable {κ : Type*} [LinearOrder κ] {key : Finset ι × Finset ι → κ} {p : ι → ℝ}

/-! ### The two inequalities -/

/-- **Marked pairs, first inequality**: the red and the green pairs are enough for the surplus,
`H ≤ r + g`. -/
theorem H_le_pairProb_add (hkey : Function.Injective key) (hp : IsBias p)
    (f : (ι → Bool) → Mk 3) :
    Mk.H (readingLaw p f) ≤ pairProb p (IsRed key fun S => f (onesPoint S)) +
      pairProb p (IsGreen key fun S => f (onesPoint S)) := by
  classical
  set F : Finset ι → Mk 3 := fun S => f (onesPoint S) with hF
  -- a sum over pairs, face by face
  have hface : ∀ R : Finset ι × Finset ι → Prop, pairProb p R =
      ∑ Φ : Finset ι × Finset ι, (#{q | face q = Φ ∧ R q} : ℝ) *
        (bernWeight p (onesPoint Φ.1) * bernWeight p (onesPoint Φ.2)) := fun R => by
    rw [pairProb, ← sum_fiberwise _ face]
    refine sum_congr rfl fun Φ _ => ?_
    rw [← nsmul_eq_mul, ← sum_const, filter_filter]
    refine sum_congr (by ext q; simp [and_comm]) fun q hq => ?_
    rw [bernWeight_mul_eq_face, (mem_filter.1 hq).2.1]
  have h1 : pairProb p (IsTopBot F) = readingLaw p f .bot * readingLaw p f .top := by
    rw [pairProb_eq_sum p f fun a b => a = .top ∧ b = .bot,
      show ({a | a.1 = .top ∧ a.2 = .bot} : Finset (Mk 3 × Mk 3)) = {(.top, .bot)} by
        decide, sum_singleton, mul_comm]
  have h2 : pairProb p (IsColorPair F) = Mk.e 2 (readingLaw p f) := by
    rw [pairProb_eq_sum p f fun a b => ∃ i j, i < j ∧ a = .atom i ∧ b = .atom j,
      show ({a | ∃ i j, i < j ∧ a.1 = .atom i ∧ a.2 = .atom j} :
          Finset (Mk 3 × Mk 3)) =
        {(.atom 0, .atom 1), (.atom 0, .atom 2), (.atom 1, .atom 2)} by decide,
      Mk.e_two_three, sum_insert (by decide), sum_insert (by decide), sum_singleton,
      add_assoc]
  have h3 : pairProb p (IsTopBot F) ≤ pairProb p (IsRed key F) + pairProb p (IsGreen key F) +
      pairProb p (IsColorPair F) := by
    simp only [hface, ← sum_add_distrib, ← add_mul]
    refine sum_le_sum fun Φ _ => mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (bernWeight_nonneg hp _) (bernWeight_nonneg hp _))
    rw [← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
    convert card_topBot_le (f := F) hkey Φ
  rw [Mk.H, ← h1, ← h2]
  linarith

/-- **Marked pairs, second inequality**: the red and the green sources find room beside the strict
triples, `o r + w g ≤ (o + w) H - e₃`. -/
theorem add_pairProb_le (hkey : Function.Injective key) (hp : IsBias p) (hf : Monotone f) :
    readingLaw p f .bot * pairProb p (IsRed key fun S => f (onesPoint S)) +
        readingLaw p f .top * pairProb p (IsGreen key fun S => f (onesPoint S)) ≤
      (readingLaw p f .bot + readingLaw p f .top) * Mk.H (readingLaw p f) -
        Mk.e 3 (readingLaw p f) := by
  classical
  set F : Finset ι → Mk 3 := fun S => f (onesPoint S) with hF
  have hFm : Monotone F := hf.comp monotone_onesPoint
  obtain ⟨α, hα, hα'⟩ := exists_injective_isArrow_sources hFm hkey
  have hw : ∀ s, 0 ≤ tripleWeight p s := fun s =>
    mul_nonneg (mul_nonneg (bernWeight_nonneg hp _) (bernWeight_nonneg hp _))
      (bernWeight_nonneg hp _)
  -- the sources weigh at most as much as the receivers
  have h1 : ∑ s with IsStrictTriple F s ∨ IsRedSource key F s ∨ IsGreenSource key F s,
      tripleWeight p s ≤ ∑ t with F t.1 = .bot ∧ F t.2.2 = .top, tripleWeight p t := by
    rw [← sum_subtype_eq_sum_filter, ← sum_subtype_eq_sum_filter, subtype_univ, subtype_univ]
    calc _ = ∑ s, tripleWeight p (α s).val :=
          sum_congr rfl fun s _ => (tripleWeight_eq_of_isArrow p (hα' s)).symm
      _ = ∑ t ∈ univ.image α, tripleWeight p t.val := by
          rw [sum_image hα.injOn]
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun t => hw t.val
  -- the three families are disjoint
  have h2 : ∑ s with IsStrictTriple F s ∨ IsRedSource key F s ∨ IsGreenSource key F s,
      tripleWeight p s = ∑ s with IsStrictTriple F s, tripleWeight p s +
        ∑ s with IsRedSource key F s, tripleWeight p s +
        ∑ s with IsGreenSource key F s, tripleWeight p s := by
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    have hr : IsRedSource key F s → F s.1 = .bot := fun h => h.2.1.2
    have hg : IsGreenSource key F s → F s.1 = .top := fun h => h.2.1.1
    by_cases h1 : IsStrictTriple F s
    · obtain ⟨i, hi⟩ := exists_eq_atom_of_rowIndex h1.1 h1.2
      rw [ite_eq_left (.inl h1), ite_eq_left h1, ite_eq_right fun h => ?_, ite_eq_right fun h => ?_,
        add_zero, add_zero]
      · exact absurd ((hg h).symm.trans hi) (by simp)
      · exact absurd ((hr h).symm.trans hi) (by simp)
    · by_cases h2 : IsRedSource key F s
      · rw [ite_eq_left (.inr (.inl h2)), ite_eq_right h1, ite_eq_left h2, ite_eq_right fun h => ?_,
          zero_add, add_zero]
        exact absurd ((hr h2).symm.trans (hg h)) (by simp)
      · simp only [h1, h2, false_or, ite_false, zero_add]
  have h3 : ∑ s with IsStrictTriple F s, tripleWeight p s =
      readingLaw p f .bot * readingLaw p f .top * Mk.e 1 (readingLaw p f) +
        (readingLaw p f .bot + readingLaw p f .top) * Mk.e 2 (readingLaw p f) +
        Mk.e 3 (readingLaw p f) :=
    (sum_tripleWeight_eq_sum p f fun a =>
      rowIndex a.2.2 < rowIndex a.1 ∧ rowIndex a.1 < rowIndex a.2.1).trans (sum_strictWords _)
  have hsum : Mk.e 1 (readingLaw p f) + readingLaw p f .bot + readingLaw p f .top = 1 := by
    have h := (finiteImageLaws_subset_simplex _ (readingLaw_mem_finiteImageLaws hp hf)).2
    rw [sum_univ_mk, ← e_one] at h
    linarith
  have h4 : ∑ t with F t.1 = .bot ∧ F t.2.2 = .top, tripleWeight p t =
      readingLaw p f .bot * readingLaw p f .top := by
    have h : ∑ b, readingLaw p f b = 1 :=
      (finiteImageLaws_subset_simplex _ (readingLaw_mem_finiteImageLaws hp hf)).2
    refine (sum_tripleWeight_eq_sum p f fun a => a.1 = .bot ∧ a.2.2 = .top).trans ?_
    rw [sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ,
      ite_true]
    rw [← sum_mul, ← mul_sum, h, mul_one]
  have h5 : ∑ s with IsRedSource key F s, tripleWeight p s =
      readingLaw p f .bot * pairProb p (IsRed key F) := by
    refine Eq.trans ?_ (sum_tripleWeight_pair p f
      ⟨fun s => (s.2.1, s.2.2, s.1), fun s => (s.2.2, s.1, s.2.1), fun _ => rfl, fun _ => rfl⟩
      (fun s => ?_) .bot (IsRed key F))
    · exact sum_congr (filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl
    · simp only [tripleWeight, Equiv.coe_fn_mk]
      ring
  have h6 : ∑ s with IsGreenSource key F s, tripleWeight p s =
      readingLaw p f .top * pairProb p (IsGreen key F) := by
    refine Eq.trans ?_ (sum_tripleWeight_pair p f
      ⟨fun s => (s.2.2, s.1, s.2.1), fun s => (s.2.1, s.2.2, s.1), fun _ => rfl, fun _ => rfl⟩
      (fun s => ?_) .top (IsGreen key F))
    · exact sum_congr (filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl
    · simp only [tripleWeight, Equiv.coe_fn_mk]
      ring
  rw [h2, h3, h4, h5, h6] at h1
  rw [Mk.H]
  linear_combination h1 - readingLaw p f .bot * readingLaw p f .top * hsum

/-! ### The sharp bound with a remainder -/

/-- **The sharp bound with a remainder**: `e₃ ≤ w H - (w - o) g`, for all values of `o` and `w`. -/
theorem e_three_le_top_mul_H_sub (hkey : Function.Injective key) (hp : IsBias p) (hf : Monotone f) :
    Mk.e 3 (readingLaw p f) ≤ readingLaw p f .top * Mk.H (readingLaw p f) -
      (readingLaw p f .top - readingLaw p f .bot) *
        pairProb p (IsGreen key fun S => f (onesPoint S)) := by
  have h0 := (finiteImageLaws_subset_simplex _ (readingLaw_mem_finiteImageLaws hp hf)).1 .bot
  linear_combination add_pairProb_le hkey hp hf +
    mul_le_mul_of_nonneg_left (H_le_pairProb_add hkey hp f) h0

/-- **The sharp bound with a remainder**: `e₃ ≤ o H - (o - w) r`, for all values of `o` and `w`. -/
theorem e_three_le_bot_mul_H_sub (hkey : Function.Injective key) (hp : IsBias p) (hf : Monotone f) :
    Mk.e 3 (readingLaw p f) ≤ readingLaw p f .bot * Mk.H (readingLaw p f) -
      (readingLaw p f .bot - readingLaw p f .top) *
        pairProb p (IsRed key fun S => f (onesPoint S)) := by
  have h0 := (finiteImageLaws_subset_simplex _ (readingLaw_mem_finiteImageLaws hp hf)).1 .top
  linear_combination add_pairProb_le hkey hp hf +
    mul_le_mul_of_nonneg_left (H_le_pairProb_add hkey hp f) h0

/-! ### One equality has consequences for all biases -/

/-- A property that no pair has is satisfied with probability zero. -/
theorem pairProb_eq_zero_of_forall_not (p : ι → ℝ) {R : Finset ι × Finset ι → Prop}
    (h : ∀ q, ¬R q) : pairProb p R = 0 := by
  classical
  exact sum_eq_zero fun q hq => absurd (mem_filter.1 hq).2 (h q)

/-- For biases in `(0, 1)` every pair has positive probability. -/
theorem pairProb_eq_zero_iff (hp : FullSupport p) {R : Finset ι × Finset ι → Prop} :
    pairProb p R = 0 ↔ ∀ q, ¬R q := by
  classical
  refine ⟨fun h q hq => ?_, pairProb_eq_zero_of_forall_not p⟩
  rw [pairProb, sum_eq_zero_iff_of_nonneg fun _ _ => mul_nonneg (bernWeight_nonneg hp.isBias _)
    (bernWeight_nonneg hp.isBias _)] at h
  exact (mul_pos (bernWeight_pos hp _) (bernWeight_pos hp _)).ne' (h q (by simpa using hq))

/-- **One equality, `o > w`**: if `e₃ = o H` for some biases in `(0, 1)` with `o > w`, then there is
no red pair. -/
theorem not_isRed_of_e_three_eq (hkey : Function.Injective key) (hp : FullSupport p)
    (hf : Monotone f) (hlt : readingLaw p f .top < readingLaw p f .bot)
    (h : Mk.e 3 (readingLaw p f) =
      readingLaw p f .bot * Mk.H (readingLaw p f)) (q : Finset ι × Finset ι) :
    ¬IsRed key (fun S => f (onesPoint S)) q := by
  refine (pairProb_eq_zero_iff hp).1 (le_antisymm ?_ (pairProb_nonneg hp.isBias _)) q
  have h1 := e_three_le_bot_mul_H_sub hkey hp.isBias hf
  rw [h] at h1
  exact nonpos_of_mul_nonpos_right (by linarith) (sub_pos.2 hlt)

/-- **One equality, `w > o`**: if `e₃ = w H` for some biases in `(0, 1)` with `w > o`, then there is
no green pair. -/
theorem not_isGreen_of_e_three_eq (hkey : Function.Injective key) (hp : FullSupport p)
    (hf : Monotone f) (hlt : readingLaw p f .bot < readingLaw p f .top)
    (h : Mk.e 3 (readingLaw p f) =
      readingLaw p f .top * Mk.H (readingLaw p f)) (q : Finset ι × Finset ι) :
    ¬IsGreen key (fun S => f (onesPoint S)) q := by
  refine (pairProb_eq_zero_iff hp).1 (le_antisymm ?_ (pairProb_nonneg hp.isBias _)) q
  have h1 := e_three_le_top_mul_H_sub hkey hp.isBias hf
  rw [h] at h1
  exact nonpos_of_mul_nonpos_right (by linarith) (sub_pos.2 hlt)

/-- **One equality has consequences for all biases, `o > w`**: if an increasing map satisfies
`e₃ = o H` for some biases in `(0, 1)` with `o > w`, then it satisfies `e₃ ≤ o H` for all biases. -/
theorem e_three_le_bot_mul_H_of_eq (hp : FullSupport p) (hf : Monotone f)
    (hlt : readingLaw p f .top < readingLaw p f .bot)
    (h : Mk.e 3 (readingLaw p f) = readingLaw p f .bot * Mk.H (readingLaw p f))
    {q : ι → ℝ} (hq : IsBias q) :
    Mk.e 3 (readingLaw q f) ≤ readingLaw q f .bot * Mk.H (readingLaw q f) := by
  obtain ⟨key, hkey⟩ := Countable.exists_injective_nat (Finset ι × Finset ι)
  have h0 : pairProb q (IsRed key fun S => f (onesPoint S)) = 0 :=
    pairProb_eq_zero_of_forall_not q (not_isRed_of_e_three_eq hkey hp hf hlt h)
  simpa [h0] using e_three_le_bot_mul_H_sub hkey hq hf

/-- **One equality has consequences for all biases, `w > o`**: if an increasing map satisfies
`e₃ = w H` for some biases in `(0, 1)` with `w > o`, then it satisfies `e₃ ≤ w H` for all biases. -/
theorem e_three_le_top_mul_H_of_eq (hp : FullSupport p) (hf : Monotone f)
    (hlt : readingLaw p f .bot < readingLaw p f .top)
    (h : Mk.e 3 (readingLaw p f) = readingLaw p f .top * Mk.H (readingLaw p f))
    {q : ι → ℝ} (hq : IsBias q) :
    Mk.e 3 (readingLaw q f) ≤ readingLaw q f .top * Mk.H (readingLaw q f) := by
  obtain ⟨key, hkey⟩ := Countable.exists_injective_nat (Finset ι × Finset ι)
  have h0 : pairProb q (IsGreen key fun S => f (onesPoint S)) = 0 :=
    pairProb_eq_zero_of_forall_not q (not_isGreen_of_e_three_eq hkey hp hf hlt h)
  simpa [h0] using e_three_le_top_mul_H_sub hkey hq hf

end PosetLaws.M3
