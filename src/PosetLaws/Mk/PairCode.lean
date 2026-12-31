/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Mk.Basic
public import PosetLaws.Mk.Words
public import PosetLaws.Tools.LinearAlgebra.TriangularIndependent
public import PosetLaws.Tools.Order.BooleanZeta

/-!
# The quadratic pair code on `Mₖ`

Outline: GUIDE.md §3.7 (the space 𝒫_U and the unit-triangular product with the companion vectors);
the argument works for every `k`.

A function `p(Y) = ∑_{a ⊆ Y, F a = ⊥} α_a` on subsets `Y ⊆ U` is recorded by its bottom
monomial coefficients `α : bots F U → ℝ`.  `pairSpace F U` is the space of `α` whose `p`
vanishes at every vanishing row `Y`: `(F Y, F (U \ Y))` is `(⊥,⊥)`, `(aᵢ,⊥)`, or `(aᵢ,aⱼ)` with
`i < j`.  Main statement (`finrank_pairSpace`): for monotone `F`,
`dim pairSpace F U = h_U = #(⊥,⊤) − ∑_{i<j} #(aᵢ,aⱼ)`.
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset Module

variable {k : ℕ}

/-- Vanishing pair types: `(⊥,⊥)`, `(aᵢ,⊥)`, `(aᵢ,aⱼ)` with `i < j`. -/
def vanishType : Mk k → Mk k → Bool
  | .bot, .bot => true
  | .atom _, .bot => true
  | .atom i, .atom j => decide (i < j)
  | _, _ => false

variable {C : Type*} [DecidableEq C]

/-- Bottom subsets of `U` (the monomial index set). -/
def bots (F : Finset C → Mk k) (U : Finset C) : Finset (Finset C) :=
  U.powerset.filter (fun a => F a = .bot)

/-- Vanishing rows of `U`. -/
def vrows (F : Finset C → Mk k) (U : Finset C) : Finset (Finset C) :=
  U.powerset.filter (fun Y => vanishType (F Y) (F (U \ Y)) = true)

/-- Evaluation of `p` at `Y`: `α ↦ ∑_{a ⊆ Y} α a`. -/
noncomputable def pairEval (F : Finset C → Mk k) (U Y : Finset C) :
    Dual ℝ (bots F U → ℝ) :=
  ∑ a ∈ (Finset.univ : Finset (bots F U)).filter (fun a => a.val ⊆ Y), LinearMap.proj a

theorem pairEval_apply (F : Finset C → Mk k) (U Y : Finset C) (α : bots F U → ℝ) :
    pairEval F U Y α =
      ∑ a ∈ (Finset.univ : Finset (bots F U)).filter (fun a => a.val ⊆ Y), α a := by
  simp [pairEval]

/-- `𝒫_U` in coefficient coordinates. -/
noncomputable def pairSpace (F : Finset C → Mk k) (U : Finset C) :
    Submodule ℝ (bots F U → ℝ) :=
  ⨅ Y ∈ vrows F U, LinearMap.ker (pairEval F U Y)

/-- The pair functional `h_U = [x^U] H`: ordered `(⊥,⊤)` pairs minus ordered pairs of distinct
atoms `(aᵢ, aⱼ)`, `i < j`. -/
def pairCoeff (F : Finset C → Mk k) (U : Finset C) : ℝ :=
  (wordCount F [.bot, .top] U : ℝ) -
    ∑ ij ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun ij => ij.1 < ij.2),
      (wordCount F [.atom ij.1, .atom ij.2] U : ℝ)

/-! ### The companion product and its triangularity -/

/-- The companion test vector of a row `Y'`: `a ↦ (-1)^|a| [a ⊆ U \ Y']`. -/
def companion (F : Finset C → Mk k) (U Y' : Finset C) : bots F U → ℝ :=
  fun a => if a.val ⊆ U \ Y' then (-1 : ℝ) ^ a.val.card else 0

/-- Row group: `⊥ ↦ 0`, `atom i ↦ k - i` (decreasing first atom index), `⊤ ↦ 0`. -/
def rowGroup : Mk k → ℕ
  | .bot => 0
  | .atom i => k - i.val
  | .top => 0

theorem mem_vrows_iff (F : Finset C → Mk k) (U Y : Finset C) :
    Y ∈ vrows F U ↔ Y ⊆ U ∧ vanishType (F Y) (F (U \ Y)) = true := by
  simp [vrows]

theorem vanish_bot_of_le {x y z : Mk k} (h : vanishType x y = true) (hx : z ≤ x)
    (hy : z ≤ y) : z = .bot := by
  cases x with
  | bot => exact (le_bot_iff' z).1 hx
  | top => cases y <;> simp [vanishType] at h
  | atom i =>
    cases y with
    | bot => exact (le_bot_iff' z).1 hy
    | top => simp [vanishType] at h
    | atom j =>
      simp only [vanishType, decide_eq_true_eq] at h
      rw [le_atom_iff] at hx hy
      rcases hx with rfl | rfl
      · rfl
      · rcases hy with h' | h'
        · cases h'
        · have hij := Mk.atom.inj h'
          subst hij
          exact absurd h (lt_irrefl _)

theorem vanish_first {x y : Mk k} (h : vanishType x y = true) :
    x = .bot ∨ ∃ i, x = .atom i := by
  cases x with
  | bot => exact Or.inl rfl
  | top => cases y <;> simp [vanishType] at h
  | atom i => exact Or.inr ⟨i, rfl⟩

theorem vanish_second {x y : Mk k} (h : vanishType x y = true) :
    y = .bot ∨ ∃ i, y = .atom i := by
  cases y with
  | bot => exact Or.inl rfl
  | top => cases x <;> simp [vanishType] at h
  | atom i => exact Or.inr ⟨i, rfl⟩

theorem vanish_atom_second {x : Mk k} {i : Fin k} (h : vanishType x (.atom i) = true) :
    ∃ j : Fin k, x = .atom j ∧ j < i := by
  cases x with
  | bot => simp [vanishType] at h
  | top => simp [vanishType] at h
  | atom j => exact ⟨j, rfl, by simpa [vanishType] using h⟩

theorem empty_bot (F : Finset C → Mk k) (hF : Monotone F) {U Y : Finset C}
    (hY : Y ∈ vrows F U) : F ∅ = .bot := by
  rw [mem_vrows_iff] at hY
  exact vanish_bot_of_le hY.2 (hF (Finset.empty_subset Y)) (hF (Finset.empty_subset _))

theorem pairEval_companion_eq (F : Finset C → Mk k) {U Y : Finset C} (hY : Y ⊆ U)
    (Y' : Finset C) :
    pairEval F U Y (companion F U Y') =
      ∑ a ∈ (Y \ Y').powerset.filter (fun a => F a = .bot), (-1 : ℝ) ^ a.card := by
  rw [pairEval_apply]
  have h1 : ∑ a ∈ (Finset.univ : Finset (bots F U)).filter (fun a => a.val ⊆ Y),
        companion F U Y' a
      = ∑ a ∈ ((Finset.univ : Finset (bots F U)).filter (fun a => a.val ⊆ Y)).filter
          (fun a => a.val ⊆ U \ Y'), (-1 : ℝ) ^ a.val.card := by
    simp only [Finset.sum_filter, companion]
  rw [h1]
  have hsub : ∀ x : Finset C, x ⊆ Y \ Y' → x ⊆ U := fun x hx =>
    hx.trans (Finset.sdiff_subset.trans hY)
  have hmem : ∀ x ∈ (Y \ Y').powerset.filter (fun a => F a = .bot), x ∈ bots F U := by
    intro x hx
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hsub x (Finset.mem_powerset.1 h2)), h3⟩
  refine Finset.sum_bij' (fun a _ => a.val) (fun x hx => ⟨x, hmem x hx⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, (Finset.mem_filter.1 a.property).2⟩
    intro z hz
    exact Finset.mem_sdiff.2 ⟨ha.1 hz, (Finset.mem_sdiff.1 (ha.2 hz)).2⟩
  · intro x hx
    have hx' := Finset.mem_filter.1 hx
    have hxs := Finset.mem_powerset.1 hx'.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun z hz => (Finset.mem_sdiff.1 (hxs hz)).1, fun z hz => ?_⟩
    exact Finset.mem_sdiff.2 ⟨hY ((Finset.mem_sdiff.1 (hxs hz)).1), (Finset.mem_sdiff.1 (hxs hz)).2⟩
  · intro a ha
    rfl
  · intro x hx
    rfl
  · intro a ha
    rfl

/-- The product entry: `pairEval Y (companion Y') = [Y ⊆ Y'] − ∑_{a ⊆ Y \ Y', F a ≠ ⊥} (-1)^|a|`. -/
theorem pairEval_companion (F : Finset C → Mk k) {U Y : Finset C} (hY : Y ⊆ U)
    (Y' : Finset C) :
    pairEval F U Y (companion F U Y') =
      (if Y ⊆ Y' then 1 else 0) -
        ∑ a ∈ (Y \ Y').powerset.filter (fun a => F a ≠ .bot), (-1 : ℝ) ^ a.card := by
  rw [pairEval_companion_eq F hY Y']
  have hsplit : ∑ a ∈ (Y \ Y').powerset.filter (fun a => F a = .bot), (-1 : ℝ) ^ a.card
      + ∑ a ∈ (Y \ Y').powerset.filter (fun a => ¬ F a = .bot), (-1 : ℝ) ^ a.card
      = ∑ m ∈ (Y \ Y').powerset, (-1 : ℝ) ^ m.card :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [Tools.sum_powerset_neg_one_pow_card_ring] at hsplit
  have hc : (if Y \ Y' = ∅ then (1 : ℝ) else 0) = if Y ⊆ Y' then 1 else 0 := by
    simp only [Finset.sdiff_eq_empty_iff_subset]
  rw [hc] at hsplit
  simp only [ne_eq]
  linarith

/-- Diagonal entries are one. -/
theorem pairEval_companion_self (F : Finset C → Mk k) (hF : Monotone F) {U Y : Finset C}
    (hY : Y ∈ vrows F U) : pairEval F U Y (companion F U Y) = 1 := by
  have hYU : Y ⊆ U := ((mem_vrows_iff F U Y).1 hY).1
  have hF0 := empty_bot F hF hY
  rw [pairEval_companion F hYU Y]
  simp [Finset.filter_singleton, hF0]

/-- Off-diagonal nonzero entries go strictly up in the order (group, size). -/
theorem pairEval_companion_triangular (F : Finset C → Mk k) (hF : Monotone F)
    {U Y Y' : Finset C} (hY : Y ∈ vrows F U) (hY' : Y' ∈ vrows F U) (hne : Y ≠ Y')
    (h : pairEval F U Y (companion F U Y') ≠ 0) :
    toLex (rowGroup (F Y), Y.card) < toLex (rowGroup (F Y'), Y'.card) := by
  have hYU : Y ⊆ U := ((mem_vrows_iff F U Y).1 hY).1
  have hYv := ((mem_vrows_iff F U Y).1 hY).2
  have hY'v := ((mem_vrows_iff F U Y').1 hY').2
  rw [pairEval_companion F hYU Y'] at h
  by_cases hsub : Y ⊆ Y'
  · have hcard : Y.card < Y'.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
    have hFle : F Y ≤ F Y' := hF hsub
    rcases vanish_first hYv with h1 | ⟨i, h1⟩ <;>
      rcases vanish_first hY'v with h2 | ⟨j, h2⟩ <;>
      rw [h1, h2] at hFle ⊢
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hcard⟩)
    · exact Prod.Lex.toLex_lt_toLex.2
        (Or.inl (show 0 < k - j.val from by have := j.isLt; omega))
    · cases (le_bot_iff' _).1 hFle
    · rcases (atom_le_iff i _).1 hFle with h3 | h3
      · have hij := Mk.atom.inj h3
        subst hij
        exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, hcard⟩)
      · cases h3
  · rw [ite_eq_right hsub, zero_sub, neg_ne_zero] at h
    obtain ⟨a, ha, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.mem_filter, Finset.mem_powerset] at ha
    obtain ⟨haS, haF⟩ := ha
    have haY : a ⊆ Y := haS.trans Finset.sdiff_subset
    have haU : a ⊆ U \ Y' := haS.trans (Finset.sdiff_subset_sdiff hYU (subset_refl _))
    have hFaY : F a ≤ F Y := hF haY
    have hFaU : F a ≤ F (U \ Y') := hF haU
    have hFYne : F Y ≠ .bot := by
      intro h0
      rw [h0] at hFaY
      exact haF ((le_bot_iff' _).1 hFaY)
    rcases vanish_first hYv with h1 | ⟨i, h1⟩
    · exact absurd h1 hFYne
    rw [h1] at hFaY
    have hFa : F a = .atom i := by
      rcases (le_atom_iff _ _).1 hFaY with h4 | h4
      · exact absurd h4 haF
      · exact h4
    rw [hFa] at hFaU
    rcases (atom_le_iff i _).1 hFaU with h4 | h4
    swap
    · exfalso
      rcases vanish_second hY'v with h5 | ⟨l, h5⟩
      · rw [h4] at h5; cases h5
      · rw [h4] at h5; cases h5
    rw [h4] at hY'v
    obtain ⟨j, hj1, hj2⟩ := vanish_atom_second hY'v
    rw [h1, hj1]
    have hj2' : j.val < i.val := hj2
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (show k - i.val < k - j.val from by
      have := i.isLt; omega))

/-- The vanishing rows are independent. -/
theorem linearIndependent_pairEval (F : Finset C → Mk k) (hF : Monotone F)
    (U : Finset C) :
    LinearIndependent ℝ (fun Y : vrows F U => pairEval F U Y.val) := by
  refine PosetLaws.Tools.linearIndependent_of_triangular _
    (fun Y : vrows F U => companion F U Y.val)
    (fun Y : vrows F U => toLex (rowGroup (F Y.val), Y.val.card)) ?_ ?_
  · exact fun Y => by rw [pairEval_companion_self F hF Y.property]; exact one_ne_zero
  · intro Y Y' hne h
    exact pairEval_companion_triangular F hF Y.property Y'.property (fun e => hne (Subtype.ext e)) h

/-! ### Dimension count -/

/-- Independent rows: `dim 𝒫_U = #bots − #rows`. -/
theorem finrank_pairSpace_eq_card (F : Finset C → Mk k) (U : Finset C)
    (hli : LinearIndependent ℝ (fun Y : vrows F U => pairEval F U Y.val)) :
    finrank ℝ (pairSpace F U) + (vrows F U).card = (bots F U).card := by
  obtain ⟨W, hWdef⟩ : ∃ W : Submodule ℝ (Module.Dual ℝ (bots F U → ℝ)),
      W = Submodule.span ℝ (Set.range fun Y : vrows F U => pairEval F U Y.val) := ⟨_, rfl⟩
  have key : pairSpace F U = W.dualCoannihilator := by
    ext v
    rw [Submodule.mem_dualCoannihilator]
    simp only [pairSpace, Submodule.mem_iInf, LinearMap.mem_ker]
    constructor
    · intro h φ hφ
      have hle : W ≤ LinearMap.ker (Module.Dual.eval ℝ (bots F U → ℝ) v) := by
        rw [hWdef]
        apply Submodule.span_le.mpr
        rintro x ⟨Y, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply]
        exact h Y.val Y.property
      have hφ' := hle hφ
      rw [LinearMap.mem_ker, Module.Dual.eval_apply] at hφ'
      exact hφ'
    · intro h Y hY
      refine h (pairEval F U Y) ?_
      rw [hWdef]
      exact Submodule.subset_span (Set.mem_range_self (⟨Y, hY⟩ : vrows F U))
  have hW : finrank ℝ W = (vrows F U).card := by
    rw [hWdef, finrank_span_eq_card hli, Fintype.card_coe]
  have hV : finrank ℝ (bots F U → ℝ) = (bots F U).card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [← key, hW, hV] at h
  omega

/-- Complement symmetry of ordered pair counts. -/
theorem card_pairs_swap (F : Finset C → Mk k) (U : Finset C) (a b : Mk k) :
    (U.powerset.filter (fun X => F X = a ∧ F (U \ X) = b)).card =
      (U.powerset.filter (fun X => F X = b ∧ F (U \ X) = a)).card := by
  refine Finset.card_nbij' (fun X => U \ X) (fun X => U \ X) ?_ ?_ ?_ ?_
  · intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hX ⊢
    obtain ⟨h1, h2, h3⟩ := hX
    exact ⟨Finset.sdiff_subset, h3, by rw [Finset.sdiff_sdiff_eq_self h1]; exact h2⟩
  · intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hX ⊢
    obtain ⟨h1, h2, h3⟩ := hX
    exact ⟨Finset.sdiff_subset, h3, by rw [Finset.sdiff_sdiff_eq_self h1]; exact h2⟩
  · intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hX
    exact Finset.sdiff_sdiff_eq_self hX.1
  · intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hX
    exact Finset.sdiff_sdiff_eq_self hX.1

/-- Bottom subsets split by the label of the complement. -/
theorem card_bots_eq (F : Finset C → Mk k) (U : Finset C) :
    (bots F U).card = ∑ ℓ, (U.powerset.filter (fun X => F X = .bot ∧ F (U \ X) = ℓ)).card := by
  conv_lhs =>
    rw [bots, Finset.card_eq_sum_card_fiberwise (f := fun X => F (U \ X)) (t := Finset.univ)
      (by intro x _; simp)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.filter_filter]

/-- Vanishing rows counted by the label pair. -/
theorem card_vrows_fiber (F : Finset C → Mk k) (U : Finset C) :
    (vrows F U).card = ∑ p : Mk k × Mk k,
      if vanishType p.1 p.2 then
        (U.powerset.filter (fun X => F X = p.1 ∧ F (U \ X) = p.2)).card else 0 := by
  unfold vrows
  rw [Finset.card_eq_sum_card_fiberwise (f := fun X => (F X, F (U \ X))) (t := Finset.univ)
    (by intro x _; simp)]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : vanishType p.1 p.2 = true
  · rw [ite_eq_left hp, Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun X _ => ?_)
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1, h2]; exact hp, Prod.ext h1 h2⟩
  · rw [ite_eq_right hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro X hX h
    apply hp
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← h1, ← h2]
    exact (Finset.mem_filter.mp hX).2

/-- Vanishing rows split by type. -/
theorem card_vrows_eq (F : Finset C → Mk k) (U : Finset C) :
    (vrows F U).card =
      (U.powerset.filter (fun X => F X = .bot ∧ F (U \ X) = .bot)).card +
      ∑ i, (U.powerset.filter (fun X => F X = .atom i ∧ F (U \ X) = .bot)).card +
      ∑ ij ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun ij => ij.1 < ij.2),
        (U.powerset.filter (fun X => F X = .atom ij.1 ∧ F (U \ X) = .atom ij.2)).card := by
  rw [card_vrows_fiber, Fintype.sum_prod_type]
  simp only [sum_univ_mk, vanishType, Bool.false_eq_true, ite_false, ite_true]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_const_zero, add_zero, decide_eq_true_eq, Finset.sum_add_distrib,
    add_assoc]

/-- The count identity `#bots − #rows = h_U`. -/
theorem card_bots_sub_card_vrows (F : Finset C → Mk k) (U : Finset C) :
    ((bots F U).card : ℝ) - (vrows F U).card = pairCoeff F U := by
  rw [card_bots_eq, card_vrows_eq, pairCoeff, PosetLaws.Mk.sum_univ_mk, wordCount_pair]
  simp only [wordCount_pair, card_pairs_swap F U (.atom _) .bot]
  push_cast
  ring

/-- **Pair code.** For monotone `F`, `dim 𝒫_U = h_U`. -/
theorem finrank_pairSpace (F : Finset C → Mk k) (hF : Monotone F) (U : Finset C) :
    (finrank ℝ (pairSpace F U) : ℝ) = pairCoeff F U := by
  rw [← card_bots_sub_card_vrows, ← finrank_pairSpace_eq_card F U
    (linearIndependent_pairEval F hF U)]
  push_cast
  ring

end PosetLaws.Mk
