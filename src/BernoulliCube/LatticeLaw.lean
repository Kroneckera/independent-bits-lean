/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.ChainLaw
public import BernoulliCube.Product
public import BernoulliCube.Tools.Order.FourFunctions
public import Mathlib.Data.Fintype.Sum

/-!
# Dependent bits from independent ones

A law `μ` on the Boolean cube satisfies the *lattice condition* if
`μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y)` for all words `x` and `y`. It is the hypothesis of the
inequality of Fortuin, Kasteleyn and Ginibre (`sum_mul_sum_le_of_lattice`).

`exists_monotone_bernProb_eq_of_lattice`: every law on `{0, 1}^ι` with the lattice condition is the
law of an increasing function of at most `2 ^ |ι| - 1` independent bits, with biases in `(0, 1)`. So
the inequality for `μ` is Harris' inequality for independent bits, seen through an increasing map.

The coordinates are sampled one after the other. The marginal law of the first coordinates satisfies
the lattice condition again, by the four functions theorem. Therefore the conditional probability
that the next coordinate is `1` increases with the past, as long as the past has positive
probability. The next coordinate is decided by a nested family of events of fresh bits
(`exists_threshold_events`), with one fresh bit for each value of the conditional probability in
`(0, 1)`. All biases lie in `(0, 1)`, so every sampled past has positive probability.
-/

@[expose] public section

open Finset

namespace BernoulliCube

variable {n : ℕ}

/-- The sum over the words with `n + 1` letters, by the first letter. -/
private theorem sum_eq_sum_cons (μ : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, μ x = ∑ u : Fin n → Bool, (μ (Fin.cons false u) + μ (Fin.cons true u)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun u _ => by
    rw [Fintype.sum_bool, add_comm]
    rfl

/-- The lattice condition for words that are written as a first letter and a rest. -/
private theorem mul_le_of_lattice_cons {μ : (Fin (n + 1) → Bool) → ℝ}
    (hμ : ∀ x y, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y)) (a b : Bool) (u v : Fin n → Bool) :
    μ (Fin.cons a u) * μ (Fin.cons b v) ≤
      μ (Fin.cons (a ⊔ b) (u ⊔ v)) * μ (Fin.cons (a ⊓ b) (u ⊓ v)) := by
  refine (hμ _ _).trans_eq ?_
  rw [mul_comm]
  congr 2 <;> ext i <;> refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The inductive form of the theorem: sampling of the coordinates one after the other. -/
private theorem exists_sampling (n : ℕ) : ∀ μ : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ μ x) →
    ∑ x, μ x = 1 → (∀ x y, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y)) →
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (q : κ → ℝ) (F : (κ → Bool) → Fin n → Bool),
      Fintype.card κ ≤ 2 ^ n - 1 ∧ FullSupport q ∧ Monotone F ∧
        ∀ x, bernProb q {y | F y = x} = μ x := by
  classical
  induction n with
  | zero =>
    refine fun μ _ h1 _ => ⟨Empty, inferInstance, inferInstance, Empty.elim, fun _ => Fin.elim0,
      by simp, fun i => i.elim, monotone_const, fun x => ?_⟩
    rw [Fintype.sum_subsingleton _ x] at h1
    rw [h1, ← bernProb_univ (Empty.elim : Empty → ℝ)]
    exact congrArg _ (Set.eq_univ_of_forall fun y => Subsingleton.elim _ _)
  | succ n ih =>
    intro μ h0 h1 hμ
    have hcons := mul_le_of_lattice_cons hμ
    -- the marginal law of the past
    set m : (Fin n → Bool) → ℝ := fun u => μ (Fin.cons false u) + μ (Fin.cons true u) with hm
    obtain ⟨κ, _, _, q, F, hcard, hq, hF, hlaw⟩ := ih m (fun u => add_nonneg (h0 _) (h0 _))
      ((sum_eq_sum_cons μ).symm.trans h1) fun u v => by
        rw [mul_comm (m (u ⊓ v))]
        exact add_mul_add_le_add_mul_add (h0 _) (h0 _) (h0 _) (h0 _) (h0 _) (h0 _) (h0 _) (h0 _)
          (hcons false false u v) (hcons true true u v) (hcons false true u v)
          (hcons true false u v)
    have hpos : ∀ y, 0 < m (F y) := fun y => by
      rw [← hlaw, bernProb_def]
      exact bernExp_pos hq (Set.indicator_nonneg fun _ _ => zero_le_one) (x₀ := y) (by simp)
    -- the conditional probability of a one increases with the past
    set h : (Fin n → Bool) → ℝ := fun u => μ (Fin.cons true u) / m u with hh
    have hhF : Monotone fun y => h (F y) := fun y y' hy => by
      rw [hh, div_le_div_iff₀ (hpos y) (hpos y')]
      have := hcons true false (F y) (F y')
      rw [inf_of_le_left (hF hy), sup_of_le_right (hF hy)] at this
      simp only [hm]
      change _ ≤ μ (Fin.cons true (F y')) * μ (Fin.cons false (F y)) at this
      linarith
    have hh0 : ∀ u, 0 ≤ h u := fun u => div_nonneg (h0 _) (add_nonneg (h0 _) (h0 _))
    have hh1 : ∀ u, h u ≤ 1 := fun u =>
      div_le_one_of_le₀ (le_add_of_nonneg_left (h0 _)) (add_nonneg (h0 _) (h0 _))
    -- fresh bits decide the next letter
    set S : Finset ℝ := {θ ∈ univ.image h | 0 < θ ∧ θ < 1} with hS
    obtain ⟨r, B, hr, hB, hBu, hBS, hB0, hB1⟩ :=
      exists_threshold_events S fun θ hθ => (mem_filter.1 hθ).2
    have hprob : ∀ u, bernProb r (B (h u)) = h u := fun u => by
      rcases (hh0 u).eq_or_lt with h' | h'
      · rw [hB0 _ h'.ge, bernProb_empty, ← h']
      rcases (hh1 u).eq_or_lt with h'' | h''
      · rw [hB1 _ h''.ge, bernProb_univ, h'']
      · exact hBS _ (mem_filter.2 ⟨mem_image_of_mem h (mem_univ u), h', h''⟩)
    refine ⟨κ ⊕ Fin #S, inferInstance, inferInstance, Sum.elim q r,
      fun w => Fin.cons (decide (w ∘ Sum.inr ∈ B (h (F (w ∘ Sum.inl))))) (F (w ∘ Sum.inl)), ?_,
      hq.sumElim hr, fun w w' hw => ?_, fun x => ?_⟩
    · have hS' : #S ≤ 2 ^ n := (card_filter_le _ _).trans (card_image_le.trans_eq (by simp))
      rw [Fintype.card_sum, Fintype.card_fin, pow_succ]
      have := Nat.one_le_two_pow (n := n)
      omega
    · have h₁ : w ∘ Sum.inl ≤ w' ∘ Sum.inl := fun i => hw _
      have h₂ : w ∘ Sum.inr ≤ w' ∘ Sum.inr := fun i => hw _
      refine Fin.cons_le_cons.2 ⟨Bool.le_iff_imp.2 fun hb => ?_, hF h₁⟩
      exact decide_eq_true (hB (hhF h₁) (hBu _ h₂ (of_decide_eq_true hb)))
    · obtain ⟨⟨b, u⟩, rfl⟩ := (Fin.consEquiv fun _ => Bool).surjective x
      change bernProb _ {w | _ = (Fin.cons b u : Fin (n + 1) → Bool)} = μ (Fin.cons b u)
      have hy : ∀ y, bernProb r {z | Sum.elim y z ∈ {w : κ ⊕ Fin #S → Bool |
          (Fin.cons (decide (w ∘ Sum.inr ∈ B (h (F (w ∘ Sum.inl))))) (F (w ∘ Sum.inl)) :
            Fin (n + 1) → Bool) = Fin.cons b u}} =
          {y | F y = u}.indicator (fun _ => if b then h u else 1 - h u) y := fun y => by
        simp only [Set.mem_ofPred_eq, Sum.elim_comp_inr, Sum.elim_comp_inl, Fin.cons_inj]
        by_cases hyu : F y = u
        · rw [Set.indicator_of_mem (show y ∈ {y | F y = u} from hyu)]
          simp only [hyu, and_true]
          cases b
          · simp only [decide_eq_false_iff_not, Bool.false_eq_true, ite_false]
            exact (bernProb_compl r (B (h u))).trans (by rw [hprob])
          · simp only [decide_eq_true_eq, ite_true]
            exact hprob u
        · rw [Set.indicator_of_notMem (show y ∉ {y | F y = u} from hyu)]
          simp [hyu, bernProb_empty]
      rw [bernProb_sumElim, bernExp_congr q hy, bernExp_indicator_const, hlaw]
      have hmul : h u * m u = μ (Fin.cons true u) := by
        rcases eq_or_ne (m u) 0 with hmu | hmu
        · rw [hmu, mul_zero]
          exact le_antisymm (h0 _) (hmu ▸ le_add_of_nonneg_left (h0 _))
        · exact div_mul_cancel₀ _ hmu
      cases b
      · simp only [Bool.false_eq_true, ite_false, sub_mul, one_mul, hmul]
        exact add_sub_cancel_right _ _
      · exact hmul

/-- **Dependent bits from independent ones.** Let `μ` be a law on `{0, 1}^ι` with the lattice
condition `μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y)`. Then `μ` is the law of an increasing function of at
most `2 ^ |ι| - 1` independent bits, with biases in `(0, 1)`. -/
theorem exists_monotone_bernProb_eq_of_lattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : (ι → Bool) → ℝ} (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1)
    (hμ : ∀ x y, μ x * μ y ≤ μ (x ⊓ y) * μ (x ⊔ y)) :
    ∃ N ≤ 2 ^ Fintype.card ι - 1, ∃ (q : Fin N → ℝ) (F : (Fin N → Bool) → ι → Bool),
      FullSupport q ∧ Monotone F ∧ ∀ x, bernProb q {y | F y = x} = μ x := by
  set e := Fintype.equivFin ι
  obtain ⟨κ, _, _, q, F, hcard, hq, hF, hlaw⟩ := exists_sampling (Fintype.card ι)
    (fun x => μ (x ∘ e)) (fun x => h0 _)
    (((e.arrowCongr (Equiv.refl Bool)).symm.sum_comp μ).trans h1) fun x y => hμ (x ∘ e) (y ∘ e)
  set ε := Fintype.equivFin κ
  refine ⟨Fintype.card κ, hcard, q ∘ ε.symm, fun y => F (y ∘ ε) ∘ e, fun i => hq _,
    fun y y' hy i => hF (fun j => hy (ε j)) (e i), fun x => ?_⟩
  have hx : ∀ y, F y ∘ e = x ↔ F y = x ∘ e.symm := fun y =>
    (Equiv.eq_comp_symm e (F y) x).symm.trans (by rfl)
  have h := bernProb_comp_equiv ε (q ∘ ε.symm) {y | F y = x ∘ e.symm}
  simp only [Set.mem_ofPred_eq, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
    hlaw] at h
  simpa only [hx] using h

end BernoulliCube
