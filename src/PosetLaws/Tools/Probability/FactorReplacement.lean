/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.Product

/-!
# Replacing the factors of a product moment

Replacing the factors of a product moment by smaller calibrated ones costs a controlled amount
(tool on Mathlib and BernoulliCube). Outline: GUIDE.md §10.5.

Setting: increasing nonnegative functions `U i`, `T i`, `V i` on a Bernoulli cube such that,
for every increasing nonnegative test `W`,
`0 ≤ E[(U i - V i) W] ≤ E[T i W] - E W` (`IsCalibrated`, provided by
`IsotonicCalibration.lean`). Write `u_S = E ∏_{i ∈ S} U i`, `v_S = E ∏_{i ∈ S} V i` and
`D_{i,A} = E[T i ∏_{j ∈ A} U j] - u_A` (`replacementCost`).

Statements in words: the recursion `R_∅ = 0`, `R_S = ∑_{i ∈ S} (D_{i, S \ i} + R_{S \ i})`
(`replaceBound`, unfolding lemma `replaceBound_eq`) bounds the loss of replacing all factors:
`0 ≤ u_S - v_S ≤ R_S` (`factor_replacement`), hence
`0 ≤ u_S u_T - v_S v_T ≤ R_S u_T + u_S R_T` (`factor_replacement_mul`). Each `D_{i,A}` is
nonnegative (`replacementCost_nonneg`). The proof replaces the factors one at a time
(`bernExp_sub_replace_step`): replacing factor `i` with the other current factors `W` costs at
most `E[T i W] - E W`; the first term is at most the one with all factors `U` (the lower
calibration bound with `T i` as an extra test, `factor_replacement_lower`), and the second at
least `u_{S \ i} - R_{S \ i}` by the bound for the shorter set
(`factor_replacement_partial_le`).
-/

@[expose] public section

namespace PosetLaws.Tools

open Finset BernoulliCube

/-! ### The replacement bound -/

section ReplaceBound

variable {κ M : Type*} [DecidableEq κ] [AddCommMonoid M]

/-- The replacement bound with an explicit recursion depth (an auxiliary of `replaceBound`). -/
def replaceBoundAux (D : κ → Finset κ → M) : ℕ → Finset κ → M
  | 0, _ => 0
  | k + 1, S => ∑ i ∈ S, (D i (S.erase i) + replaceBoundAux D k (S.erase i))

/-- The replacement bound `R_S = ∑_{i ∈ S} (D i (S \ {i}) + R_{S \ {i}})`, `R_∅ = 0`. -/
def replaceBound (D : κ → Finset κ → M) (S : Finset κ) : M :=
  replaceBoundAux D S.card S

/-- The defining recursion of the replacement bound. -/
theorem replaceBound_eq (D : κ → Finset κ → M) (S : Finset κ) :
    replaceBound D S = ∑ i ∈ S, (D i (S.erase i) + replaceBound D (S.erase i)) := by
  unfold replaceBound
  rcases h : S.card with _ | k
  · rw [card_eq_zero.1 h, sum_empty]
    rfl
  · refine sum_congr rfl fun i hi => ?_
    rw [card_erase_of_mem hi, h, Nat.add_sub_cancel]

@[simp]
theorem replaceBound_empty (D : κ → Finset κ → M) : replaceBound D ∅ = 0 := by
  rw [replaceBound_eq, sum_empty]

/-- Nonnegative costs give a nonnegative replacement bound. -/
theorem replaceBound_nonneg [PartialOrder M] [IsOrderedAddMonoid M] {D : κ → Finset κ → M}
    (hD : ∀ i A, 0 ≤ D i A) (S : Finset κ) : 0 ≤ replaceBound D S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [replaceBound_eq]
    exact sum_nonneg fun i hi => add_nonneg (hD _ _) (ih _ (erase_ssubset hi))

/-- The replacement bound only reads the costs `D i A` with `i ∉ A`. -/
theorem replaceBound_congr {D D' : κ → Finset κ → M} (h : ∀ i A, i ∉ A → D i A = D' i A)
    (S : Finset κ) : replaceBound D S = replaceBound D' S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [replaceBound_eq, replaceBound_eq D']
    exact sum_congr rfl fun i hi => by
      rw [h i _ (notMem_erase i S), ih _ (erase_ssubset hi)]

/-- Costs that vanish whenever `i ∉ A` give a zero replacement bound. -/
theorem replaceBound_eq_zero {D : κ → Finset κ → M} (hD : ∀ i A, i ∉ A → D i A = 0)
    (S : Finset κ) : replaceBound D S = 0 := by
  rw [replaceBound_congr (D' := fun _ _ => 0) hD]
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [replaceBound_eq]
    exact sum_eq_zero fun i hi => by rw [ih _ (erase_ssubset hi), add_zero]

end ReplaceBound

/-! ### Replacing factors -/

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- The cost `E[T i ∏_{j ∈ A} U j] - E ∏_{j ∈ A} U j` of the factor `i` against the factors `A`. -/
def replacementCost (p : ι → ℝ) (U T : κ → (ι → Bool) → ℝ) (i : κ) (A : Finset κ) : ℝ :=
  bernExp p (fun x => T i x * ∏ j ∈ A, U j x) - bernExp p (fun x => ∏ j ∈ A, U j x)

/-- The calibration hypothesis of a replacement `V` of the factor `U`, with test `T`: for every
increasing nonnegative `W`, `0 ≤ E[(U - V) W] ≤ E[T W] - E W`. -/
def IsCalibrated (p : ι → ℝ) (U T V : (ι → Bool) → ℝ) : Prop :=
  ∀ W : (ι → Bool) → ℝ, Monotone W → (∀ x, 0 ≤ W x) →
    0 ≤ bernExp p (fun x => (U x - V x) * W x) ∧
      bernExp p (fun x => (U x - V x) * W x) ≤ bernExp p (fun x => T x * W x) - bernExp p W

variable {p : ι → ℝ} {U T V : κ → (ι → Bool) → ℝ}

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- A product `∏_{A} f · ∏_{B} g` of increasing nonnegative factors is increasing. -/
private theorem monotone_prod_mul_prod {f g : κ → (ι → Bool) → ℝ} (hf : ∀ i, Monotone (f i))
    (hf0 : ∀ i x, 0 ≤ f i x) (hg : ∀ i, Monotone (g i)) (hg0 : ∀ i x, 0 ≤ g i x)
    (A B : Finset κ) : Monotone fun x => (∏ j ∈ A, f j x) * ∏ j ∈ B, g j x :=
  (Monotone.finsetProd (fun j _ => hf j) fun j _ => hf0 j).mul
    (Monotone.finsetProd (fun j _ => hg j) fun j _ => hg0 j)
    (fun x => prod_nonneg fun j _ => hf0 j x) fun x => prod_nonneg fun j _ => hg0 j x

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- A product `∏_{A} f · ∏_{B} g` of nonnegative factors is nonnegative. -/
private theorem prod_mul_prod_nonneg {f g : κ → (ι → Bool) → ℝ} (hf0 : ∀ i x, 0 ≤ f i x)
    (hg0 : ∀ i x, 0 ≤ g i x) (A B : Finset κ) (x : ι → Bool) :
    0 ≤ (∏ j ∈ A, f j x) * ∏ j ∈ B, g j x :=
  mul_nonneg (prod_nonneg fun j _ => hf0 j x) (prod_nonneg fun j _ => hg0 j x)

omit [DecidableEq κ] in
/-- A replacement cost of increasing nonnegative calibrated factors is nonnegative. -/
theorem replacementCost_nonneg (hU : ∀ i, Monotone (U i)) (hU0 : ∀ i x, 0 ≤ U i x)
    (hcal : ∀ i, IsCalibrated p (U i) (T i) (V i)) (i : κ) (A : Finset κ) :
    0 ≤ replacementCost p U T i A :=
  have h := hcal i (fun x => ∏ j ∈ A, U j x)
    (Monotone.finsetProd (fun j _ => hU j) fun j _ => hU0 j)
    fun x => prod_nonneg fun j _ => hU0 j x
  h.1.trans h.2

/-- One replacement step: in `W₀ ∏_{B} V ∏_{S \ B} U`, replacing the factor `U i`, `i ∈ S \ B`,
by `V i` lowers the expectation by `E[(U i - V i) W₀ ∏_{B} V ∏_{S \ insert i B} U]`. -/
theorem bernExp_sub_replace_step (W₀ : (ι → Bool) → ℝ) {S B : Finset κ} {i : κ} (hiS : i ∈ S)
    (hi : i ∉ B) :
    bernExp p (fun x => W₀ x * ((∏ j ∈ B, V j x) * ∏ j ∈ S \ B, U j x)) -
        bernExp p (fun x => W₀ x * ((∏ j ∈ insert i B, V j x) * ∏ j ∈ S \ insert i B, U j x)) =
      bernExp p (fun x => (U i x - V i x) *
        (W₀ x * ((∏ j ∈ B, V j x) * ∏ j ∈ S \ insert i B, U j x))) := by
  rw [← bernExp_sub]
  refine bernExp_congr p fun x => ?_
  rw [prod_insert hi, sdiff_insert,
    ← mul_prod_erase (S \ B) (fun j => U j x) (mem_sdiff.2 ⟨hiS, hi⟩)]
  ring

/-- Lower bound with an extra test: replacing the factors of `∏_S U` in `B ⊆ S` by `V` does not
increase the expectation of the product times an increasing nonnegative test `W₀`. -/
theorem factor_replacement_lower (hU : ∀ i, Monotone (U i)) (hU0 : ∀ i x, 0 ≤ U i x)
    (hV : ∀ i, Monotone (V i)) (hV0 : ∀ i x, 0 ≤ V i x)
    (hcal : ∀ i, IsCalibrated p (U i) (T i) (V i)) {W₀ : (ι → Bool) → ℝ}
    (hW₀ : Monotone W₀) (hW₀0 : ∀ x, 0 ≤ W₀ x) {S B : Finset κ} (hBS : B ⊆ S) :
    bernExp p (fun x => W₀ x * ((∏ j ∈ B, V j x) * ∏ j ∈ S \ B, U j x)) ≤
      bernExp p (fun x => W₀ x * ∏ j ∈ S, U j x) := by
  induction B using Finset.induction_on with
  | empty => exact (bernExp_congr p fun x => by simp).le
  | @insert i B hi ih =>
    have hstep := bernExp_sub_replace_step (p := p) (U := U) (V := V) W₀
      (hBS (mem_insert_self i B)) hi
    have hcal_i := (hcal i (fun x => W₀ x * ((∏ j ∈ B, V j x) * ∏ j ∈ S \ insert i B, U j x))
      (hW₀.mul (monotone_prod_mul_prod hV hV0 hU hU0 _ _) hW₀0
        (prod_mul_prod_nonneg hV0 hU0 _ _))
      fun x => mul_nonneg (hW₀0 x) (prod_mul_prod_nonneg hV0 hU0 _ _ x)).1
    linarith [ih ((subset_insert i B).trans hBS)]

/-- The upper bound after replacing the factors in `B ⊆ S`: the loss is at most the sum of the
costs `D_{i, S \ i} + R_{S \ i}` over `i ∈ B`. -/
theorem factor_replacement_partial_le (hU : ∀ i, Monotone (U i)) (hU0 : ∀ i x, 0 ≤ U i x)
    (hT : ∀ i, Monotone (T i)) (hT0 : ∀ i x, 0 ≤ T i x) (hV : ∀ i, Monotone (V i))
    (hV0 : ∀ i x, 0 ≤ V i x) (hcal : ∀ i, IsCalibrated p (U i) (T i) (V i)) (S : Finset κ) :
    ∀ B ⊆ S, bernExp p (fun x => ∏ i ∈ S, U i x) -
        bernExp p (fun x => (∏ j ∈ B, V j x) * ∏ j ∈ S \ B, U j x) ≤
      ∑ i ∈ B, (replacementCost p U T i (S.erase i) +
        replaceBound (replacementCost p U T) (S.erase i)) := by
  have hD : ∀ i A, 0 ≤ replacementCost p U T i A := replacementCost_nonneg hU hU0 hcal
  induction S using Finset.strongInduction with
  | H S ih =>
    intro B hBS
    induction B using Finset.induction_on with
    | empty => simp
    | @insert i B hi ihB =>
      have hiS : i ∈ S := hBS (mem_insert_self i B)
      have hBS' : B ⊆ S := (subset_insert i B).trans hBS
      have hBe : B ⊆ S.erase i := fun j hj => mem_erase.2 ⟨fun h => hi (h ▸ hj), hBS' hj⟩
      -- replacing the factor `i` against the current product `W`
      have hstep := bernExp_sub_replace_step (p := p) (U := U) (V := V) (fun _ => 1) hiS hi
      simp only [one_mul] at hstep
      have hcal_i := (hcal i (fun x => (∏ j ∈ B, V j x) * ∏ j ∈ S \ insert i B, U j x)
        (monotone_prod_mul_prod hV hV0 hU hU0 _ _) (prod_mul_prod_nonneg hV0 hU0 _ _)).2
      -- `E[T i W]` is at most `E[T i ∏_{S \ i} U]`
      have hT_i := factor_replacement_lower hU hU0 hV hV0 hcal (hT i) (hT0 i) hBe
      rw [erase_sdiff_comm, ← sdiff_insert] at hT_i
      -- `E W` is at least `u_{S \ i} - R_{S \ i}`, by the bound for the shorter set
      have hW := ih (S.erase i) (erase_ssubset hiS) B hBe
      rw [erase_sdiff_comm, ← sdiff_insert] at hW
      have hR : ∑ j ∈ B, (replacementCost p U T j ((S.erase i).erase j) +
          replaceBound (replacementCost p U T) ((S.erase i).erase j)) ≤
          replaceBound (replacementCost p U T) (S.erase i) := by
        rw [replaceBound_eq (replacementCost p U T) (S.erase i)]
        exact sum_le_sum_of_subset_of_nonneg hBe fun j _ _ =>
          add_nonneg (hD _ _) (replaceBound_nonneg hD _)
      rw [sum_insert hi, replacementCost]
      linarith [ihB hBS']

/-- **Factor replacement.** Replacing every factor `U i` of `u_S` by `V i` loses between `0` and
`R_S`. -/
theorem factor_replacement (hU : ∀ i, Monotone (U i)) (hU0 : ∀ i x, 0 ≤ U i x)
    (hT : ∀ i, Monotone (T i)) (hT0 : ∀ i x, 0 ≤ T i x) (hV : ∀ i, Monotone (V i))
    (hV0 : ∀ i x, 0 ≤ V i x) (hcal : ∀ i, IsCalibrated p (U i) (T i) (V i)) (S : Finset κ) :
    0 ≤ bernExp p (fun x => ∏ i ∈ S, U i x) - bernExp p (fun x => ∏ i ∈ S, V i x) ∧
      bernExp p (fun x => ∏ i ∈ S, U i x) - bernExp p (fun x => ∏ i ∈ S, V i x) ≤
        replaceBound (replacementCost p U T) S := by
  have hlow := factor_replacement_lower hU hU0 hV hV0 hcal (W₀ := fun _ => 1) monotone_const
    (fun _ => zero_le_one) (subset_refl S)
  have hup := factor_replacement_partial_le hU hU0 hT hT0 hV hV0 hcal S S (subset_refl S)
  simp only [one_mul, sdiff_self, bot_eq_empty, prod_empty, mul_one] at hlow hup
  rw [replaceBound_eq]
  exact ⟨sub_nonneg.2 hlow, hup⟩

/-- Factor replacement in a product of two moments:
`0 ≤ u_S u_{S'} - v_S v_{S'} ≤ R_S u_{S'} + u_S R_{S'}`. -/
theorem factor_replacement_mul (hp : IsBias p) (hU : ∀ i, Monotone (U i))
    (hU0 : ∀ i x, 0 ≤ U i x) (hT : ∀ i, Monotone (T i)) (hT0 : ∀ i x, 0 ≤ T i x)
    (hV : ∀ i, Monotone (V i)) (hV0 : ∀ i x, 0 ≤ V i x)
    (hcal : ∀ i, IsCalibrated p (U i) (T i) (V i)) (S S' : Finset κ) :
    0 ≤ bernExp p (fun x => ∏ i ∈ S, U i x) * bernExp p (fun x => ∏ i ∈ S', U i x) -
        bernExp p (fun x => ∏ i ∈ S, V i x) * bernExp p (fun x => ∏ i ∈ S', V i x) ∧
      bernExp p (fun x => ∏ i ∈ S, U i x) * bernExp p (fun x => ∏ i ∈ S', U i x) -
          bernExp p (fun x => ∏ i ∈ S, V i x) * bernExp p (fun x => ∏ i ∈ S', V i x) ≤
        replaceBound (replacementCost p U T) S * bernExp p (fun x => ∏ i ∈ S', U i x) +
          bernExp p (fun x => ∏ i ∈ S, U i x) * replaceBound (replacementCost p U T) S' := by
  obtain ⟨ha0, haR⟩ := factor_replacement hU hU0 hT hT0 hV hV0 hcal S
  obtain ⟨hb0, hbR⟩ := factor_replacement hU hU0 hT hT0 hV hV0 hcal S'
  set u := bernExp p (fun x => ∏ i ∈ S, U i x)
  set u' := bernExp p (fun x => ∏ i ∈ S', U i x)
  set v := bernExp p (fun x => ∏ i ∈ S, V i x)
  set v' := bernExp p (fun x => ∏ i ∈ S', V i x)
  have hv : 0 ≤ v := bernExp_nonneg hp fun x => prod_nonneg fun i _ => hV0 i x
  have hv' : 0 ≤ v' := bernExp_nonneg hp fun x => prod_nonneg fun i _ => hV0 i x
  have hu : 0 ≤ u := hv.trans (sub_nonneg.1 ha0)
  have hv'u' : v' ≤ u' := sub_nonneg.1 hb0
  -- `u u' - v v' = u (u' - v') + v' (u - v)`
  rw [show u * u' - v * v' = u * (u' - v') + v' * (u - v) by ring]
  refine ⟨add_nonneg (mul_nonneg hu hb0) (mul_nonneg hv' ha0), ?_⟩
  calc u * (u' - v') + v' * (u - v)
      ≤ u * replaceBound (replacementCost p U T) S' +
          u' * replaceBound (replacementCost p U T) S :=
        add_le_add (mul_le_mul_of_nonneg_left hbR hu)
          (mul_le_mul hv'u' haR ha0 (hv'.trans hv'u'))
    _ = _ := by ring

end PosetLaws.Tools
