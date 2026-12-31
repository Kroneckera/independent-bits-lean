/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import PosetLaws.Undecidability.GateMachine.Residuals
public import PosetLaws.Undecidability.Display.Closure
public import PosetLaws.Laws.Association

/-!
# Range, products and display estimates of the gate machine

On `U(B_{d+12})`, with `η = resMax (machineForms G L) t μ` and the reading
`ℓ(e) = reading d (evSet e) μ` of an event `e`:

* every internal constraint is at most `η` in absolute value (`abs_tag_le`, `abs_nbr_le`,
  `abs_gate_le`, `abs_reg_g_le`, `abs_reg_p_le`, `abs_atom_le`);
* range: `0 ≤ ℓ(e) ≤ 1 + η` (`reading_evSet_mem`), hence `0 ≤ ℓ_w ≤ 1 + 2^d η` for the user
  slots (`reading_S_mem`);
* products (`IsGateBound`, `exists_isGateBound`, `IsGateBound.abs_extProd_le`): the gate of every
  product `(a, b, c)` of the extended program gives `|ℓ_c - ℓ_a ℓ_b| ≤ K η`, with `K` depending on
  `d` only. For `η ≤ 1/8` the display lemma (`exists_display_closure`) at the gate center gives a
  law `ν ∈ U(B₁₂)` with `ℓ(c₀, E) ≈ ν(E)`, and the gate lemma
  `IsAssociated.abs_sum_inter_sub_mul_le` applies to `ν`; for `η > 1/8` the bound is trivial since
  readings are at most `2^d`;
* display (`IsDisplayBound`, `exists_isDisplayBound`, `IsDisplayBound.exists_reg`): for
  `η ≤ 1/8`, the readings `ℓ(Wᵢ, {y})` of the register display are within `C η` of a law of
  `U(B₁₂)`.

Outline: GUIDE.md §11.4.
-/

@[expose] public section

namespace PosetLaws.Undecidability.GateMachine

open Finset PosetLaws.Laws

/-! ### Pure estimates on events -/

section Pure

variable {d : ℕ}

/-- The readings of the singleton events at `c` sum to the reading of the full event at `c`. -/
theorem sum_reading_evSet_singleton (c : Cube d) (μ : Cube (d + 12) → ℝ) :
    ∑ y, reading d (evSet (c, {y})) μ = reading d (evSet (c, univ)) μ := by
  simp only [reading_evSet, Finset.sum_singleton]
  rw [Finset.mul_sum]

/-- The reading of a singleton event is a scaled atom mass. -/
theorem reading_evSet_singleton (c : Cube d) (y : Cube 12) (μ : Cube (d + 12) → ℝ) :
    reading d (evSet (c, {y})) μ = 2 ^ d * μ (Fin.append c y) := by
  rw [reading_evSet, Finset.sum_singleton]

/-- **Range.** If the full event at the tag pattern of `e` reads within `η` of `1`, then the
reading of `e` lies in `[0, 1 + η]`. -/
theorem reading_evSet_mem {μ : Cube (d + 12) → ℝ} (hμ : ∀ y, 0 ≤ μ y) (e : Event d) {η : ℝ}
    (htag : |reading d (evSet (e.1, univ)) μ - 1| ≤ η) :
    0 ≤ reading d (evSet e) μ ∧ reading d (evSet e) μ ≤ 1 + η := by
  have hT : 2 ^ d * ∑ y ∈ univ, μ (Fin.append e.1 y) ≤ 1 + η := by
    have h := (abs_le.1 htag).2
    rw [reading_evSet] at h
    linarith
  have hsub : ∑ y ∈ e.2, μ (Fin.append e.1 y) ≤ ∑ y ∈ univ, μ (Fin.append e.1 y) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hμ _
  have h2 : (0 : ℝ) ≤ 2 ^ d := by positivity
  rw [reading_evSet]
  refine ⟨mul_nonneg h2 (Finset.sum_nonneg fun y _ => hμ _), ?_⟩
  exact (mul_le_mul_of_nonneg_left hsub h2).trans hT

/-- A display bound: the constant `C` of the display lemma on `B_{d+12}`, for the readings of
events. -/
def IsDisplayBound (d : ℕ) (C : ℝ) : Prop :=
  ∀ μ ∈ closure (finiteImageLaws (Cube (d + 12))), ∀ (c : Cube d) (η : ℝ), 0 ≤ η → η ≤ 1 / 8 →
    (∀ τ : Cube d, |reading d (evSet (τ, univ)) μ - 1| ≤ η) →
    (∀ (i : Fin d) (j : Fin 12), |reading d (evSet (c, bitSet j)) μ -
      reading d (evSet (Function.update c i (!c i), bitSet j)) μ| ≤ η) →
    ∃ ν ∈ closure (finiteImageLaws (Cube 12)),
      ∀ y, |reading d (evSet (c, {y})) μ - ν y| ≤ C * η

/-- **The display lemma** for the readings of events. -/
theorem exists_isDisplayBound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ IsDisplayBound d C := by
  obtain ⟨C, hC, hD⟩ := exists_display_closure d 12
  refine ⟨C, hC, fun μ hμ c η hη0 hη18 htag hnbr => ?_⟩
  have hfair : ∀ c' : Cube d, |2 ^ d * ∑ y : Cube 12, μ (Fin.append c' y) - 1| ≤ η := by
    intro c'
    have h := htag c'
    rw [reading_evSet] at h
    exact h
  have hnbr' : ∀ (i : Fin d) (j : Fin 12),
      |2 ^ d * ∑ y with y j = true, μ (Fin.append c y) -
        2 ^ d * ∑ y with y j = true, μ (Fin.append (Function.update c i (!c i)) y)| ≤ η := by
    intro i j
    have h := hnbr i j
    rw [reading_evSet, reading_evSet] at h
    exact h
  obtain ⟨ν, hν, hνy⟩ := hD μ hμ c η hη0 hη18 hfair hnbr'
  refine ⟨ν, hν, fun y => ?_⟩
  rw [reading_evSet_singleton]
  exact hνy y

/-- The reading of an event at a display center is within `2^12 C η` of the mass of the
approximating law. -/
theorem abs_reading_evSet_sub_sum_le {μ : Cube (d + 12) → ℝ} {ν : Cube 12 → ℝ} {c : Cube d}
    {ε : ℝ} (h : ∀ y, |reading d (evSet (c, {y})) μ - ν y| ≤ ε) (E : Finset (Cube 12)) :
    |reading d (evSet (c, E)) μ - ∑ y ∈ E, ν y| ≤ 2 ^ 12 * ε := by
  have hsum : reading d (evSet (c, E)) μ = ∑ y ∈ E, reading d (evSet (c, {y})) μ := by
    rw [reading_evSet, Finset.mul_sum]
    simp only [reading_evSet, Finset.sum_singleton]
  have hcard : E.card ≤ 2 ^ 12 := by
    have h' := Finset.card_le_univ E
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h'
    exact h'
  have hcardR : (E.card : ℝ) ≤ 2 ^ 12 := by exact_mod_cast hcard
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) (h fun _ => false)
  rw [hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ y ∈ E, |reading d (evSet (c, {y})) μ - ν y| ≤ ∑ _y ∈ E, ε :=
        Finset.sum_le_sum fun y _ => h y
    _ = (E.card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ 12 * ε := mul_le_mul_of_nonneg_right hcardR hε

/-- A gate bound: the constant `K` such that a gate at a display center `c`, with bits `j₁, j₂,
j₃` and constraints within `η`, multiplies the readings of `a` and `b` into `c` within `K η`. -/
def IsGateBound (d : ℕ) (K : ℝ) : Prop :=
  ∀ μ ∈ closure (finiteImageLaws (Cube (d + 12))), ∀ (c : Cube d) (η : ℝ), 0 ≤ η →
    (∀ τ : Cube d, |reading d (evSet (τ, univ)) μ - 1| ≤ η) →
    (∀ (i : Fin d) (j : Fin 12), |reading d (evSet (c, bitSet j)) μ -
      reading d (evSet (Function.update c i (!c i), bitSet j)) μ| ≤ η) →
    ∀ (j₁ j₂ j₃ : Fin 12) (ea eb ec : Event d),
      |reading d (evSet (c, bitSet j₁)) μ - reading d (evSet ea) μ| ≤ η →
      |reading d (evSet (c, bitSet j₂)) μ + reading d (evSet ea) μ - 1| ≤ η →
      |reading d (evSet (c, bitSet j₃)) μ - reading d (evSet eb) μ| ≤ η →
      |reading d (evSet (c, bitSet j₁ ∩ bitSet j₃)) μ +
        reading d (evSet (c, bitSet j₂ ∩ bitSet j₃)) μ - reading d (evSet (c, bitSet j₃)) μ| ≤ η →
      |reading d (evSet ec) μ - reading d (evSet (c, bitSet j₁ ∩ bitSet j₃)) μ| ≤ η →
      |reading d (evSet ec) μ - reading d (evSet ea) μ * reading d (evSet eb) μ| ≤ K * η

/-- A gate bound for small residuals, from a display bound. -/
theorem IsDisplayBound.abs_gate_le_of_le {C : ℝ} (hC : IsDisplayBound d C) (hC0 : 0 ≤ C)
    {μ : Cube (d + 12) → ℝ} (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 12)))) {c : Cube d}
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8)
    (htag : ∀ τ : Cube d, |reading d (evSet (τ, univ)) μ - 1| ≤ η)
    (hnbr : ∀ (i : Fin d) (j : Fin 12), |reading d (evSet (c, bitSet j)) μ -
      reading d (evSet (Function.update c i (!c i), bitSet j)) μ| ≤ η)
    {j₁ j₂ j₃ : Fin 12} {ea eb ec : Event d}
    (h₁ : |reading d (evSet (c, bitSet j₁)) μ - reading d (evSet ea) μ| ≤ η)
    (h₂ : |reading d (evSet (c, bitSet j₂)) μ + reading d (evSet ea) μ - 1| ≤ η)
    (h₃ : |reading d (evSet (c, bitSet j₃)) μ - reading d (evSet eb) μ| ≤ η)
    (h₄ : |reading d (evSet (c, bitSet j₁ ∩ bitSet j₃)) μ +
      reading d (evSet (c, bitSet j₂ ∩ bitSet j₃)) μ - reading d (evSet (c, bitSet j₃)) μ| ≤ η)
    (h₅ : |reading d (evSet ec) μ - reading d (evSet (c, bitSet j₁ ∩ bitSet j₃)) μ| ≤ η) :
    |reading d (evSet ec) μ - reading d (evSet ea) μ * reading d (evSet eb) μ| ≤
      (8 + 9 * 2 ^ 12 * C) * η := by
  obtain ⟨ν, hν, hνy⟩ := hC μ hμ c η hη0 hη htag hnbr
  have hE : ∀ E : Finset (Cube 12),
      |reading d (evSet (c, E)) μ - ∑ y ∈ E, ν y| ≤ 2 ^ 12 * (C * η) :=
    fun E => abs_reading_evSet_sub_sum_le hνy E
  have hCη : 0 ≤ C * η := mul_nonneg hC0 hη0
  have hA := isUpperSet_bitSet j₁
  have hC' := isUpperSet_bitSet j₂
  have hH := isUpperSet_bitSet j₃
  have ha := reading_evSet_mem (fun y => nonneg_of_mem_closure hμ y) ea (htag ea.1)
  have ha0 : 0 ≤ reading d (evSet ea) μ := ha.1
  have ha1 : reading d (evSet ea) μ ≤ 9 / 8 := by linarith [ha.2]
  have eA : |∑ y ∈ bitSet j₁, ν y - reading d (evSet ea) μ| ≤ η + 2 ^ 12 * (C * η) := by
    have e1 := hE (bitSet j₁)
    rw [abs_le] at e1 h₁ ⊢
    constructor <;> linarith [e1.1, e1.2, h₁.1, h₁.2]
  have eC : |∑ y ∈ bitSet j₂, ν y - (1 - reading d (evSet ea) μ)| ≤ η + 2 ^ 12 * (C * η) := by
    have e2 := hE (bitSet j₂)
    rw [abs_le] at e2 h₂ ⊢
    constructor <;> linarith [e2.1, e2.2, h₂.1, h₂.2]
  have eAH : |∑ y ∈ bitSet j₁ ∩ bitSet j₃, ν y + ∑ y ∈ bitSet j₂ ∩ bitSet j₃, ν y -
      ∑ y ∈ bitSet j₃, ν y| ≤ η + 3 * (2 ^ 12 * (C * η)) := by
    have e1 := hE (bitSet j₁ ∩ bitSet j₃)
    have e2 := hE (bitSet j₂ ∩ bitSet j₃)
    have e3 := hE (bitSet j₃)
    rw [abs_le] at e1 e2 e3 h₄ ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, h₄.1, h₄.2]
  have hkey := (isAssociated_of_mem_closure hν).abs_sum_inter_sub_mul_le
    (closure_finiteImageLaws_subset_simplex hν) (A := bitSet j₁) (C := bitSet j₂)
    (H := bitSet j₃) hA hC' hH (a := reading d (evSet ea) μ)
    (η₁ := η + 2 ^ 12 * (C * η)) (η₂ := η + 2 ^ 12 * (C * η))
    (η₃ := η + 3 * (2 ^ 12 * (C * η))) eA eC eAH
  have q1 : |∑ y ∈ bitSet j₃, ν y - reading d (evSet (c, bitSet j₃)) μ| ≤ 2 ^ 12 * (C * η) := by
    rw [abs_sub_comm]; exact hE _
  have e12 := hE (bitSet j₁ ∩ bitSet j₃)
  have p1 : |reading d (evSet ea) μ * (∑ y ∈ bitSet j₃, ν y -
      reading d (evSet (c, bitSet j₃)) μ)| ≤ 9 / 8 * (2 ^ 12 * (C * η)) := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact mul_le_mul ha1 q1 (abs_nonneg _) (by norm_num)
  have p2 : |reading d (evSet ea) μ * (reading d (evSet (c, bitSet j₃)) μ -
      reading d (evSet eb) μ)| ≤ 9 / 8 * η := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact mul_le_mul ha1 h₃ (abs_nonneg _) (by norm_num)
  have hdec : reading d (evSet ec) μ - reading d (evSet ea) μ * reading d (evSet eb) μ =
      (reading d (evSet ec) μ - reading d (evSet (c, bitSet j₁ ∩ bitSet j₃)) μ) +
      (reading d (evSet (c, bitSet j₁ ∩ bitSet j₃)) μ - ∑ y ∈ bitSet j₁ ∩ bitSet j₃, ν y) +
      (∑ y ∈ bitSet j₁ ∩ bitSet j₃, ν y - reading d (evSet ea) μ * ∑ y ∈ bitSet j₃, ν y) +
      reading d (evSet ea) μ * (∑ y ∈ bitSet j₃, ν y - reading d (evSet (c, bitSet j₃)) μ) +
      reading d (evSet ea) μ * (reading d (evSet (c, bitSet j₃)) μ - reading d (evSet eb) μ) := by
    ring
  have f2 := abs_le.mp e12
  have f5 := abs_le.mp h₅
  have fk := abs_le.mp hkey
  have fp1 := abs_le.mp p1
  have fp2 := abs_le.mp p2
  rw [hdec, abs_le]
  constructor <;> linarith [f2.1, f2.2, f5.1, f5.2, fk.1, fk.2, fp1.1, fp1.2, fp2.1, fp2.2]

/-- A gate bound for large residuals: readings of events are at most `2^d`. -/
theorem abs_gate_le_of_gt {μ : Cube (d + 12) → ℝ}
    (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 12)))) {η : ℝ} (hη : 1 / 8 < η)
    (ea eb ec : Event d) :
    |reading d (evSet ec) μ - reading d (evSet ea) μ * reading d (evSet eb) μ| ≤
      8 * (2 ^ d + 4 ^ d) * η := by
  have hμ' : ∀ y, 0 ≤ μ y := fun y => nonneg_of_mem_closure hμ y
  have hs := closure_finiteImageLaws_subset_simplex hμ
  have hc0 := reading_nonneg d (evSet ec) hμ'
  have hc1 := reading_le d (evSet ec) hs
  have ha0 := reading_nonneg d (evSet ea) hμ'
  have ha1 := reading_le d (evSet ea) hs
  have hb0 := reading_nonneg d (evSet eb) hμ'
  have hb1 := reading_le d (evSet eb) hs
  have hd0 : (0 : ℝ) ≤ 2 ^ d := by positivity
  have hP0 : 0 ≤ reading d (evSet ea) μ * reading d (evSet eb) μ := mul_nonneg ha0 hb0
  have hP1 : reading d (evSet ea) μ * reading d (evSet eb) μ ≤ 2 ^ d * 2 ^ d :=
    mul_le_mul ha1 hb1 hb0 hd0
  have hb : |reading d (evSet ec) μ - reading d (evSet ea) μ * reading d (evSet eb) μ| ≤
      2 ^ d + 2 ^ d * 2 ^ d := by
    rw [abs_le]; constructor <;> linarith
  have h4 : (4 : ℝ) ^ d = 2 ^ d * 2 ^ d := by
    rw [← mul_pow]; norm_num
  have hS : 0 ≤ (2 : ℝ) ^ d + 4 ^ d := by positivity
  have h8 : (1 : ℝ) ≤ 8 * η := by linarith
  calc |reading d (evSet ec) μ - reading d (evSet ea) μ * reading d (evSet eb) μ|
      ≤ 2 ^ d + 2 ^ d * 2 ^ d := hb
    _ = 1 * (2 ^ d + 4 ^ d) := by rw [h4]; ring
    _ ≤ 8 * η * (2 ^ d + 4 ^ d) := mul_le_mul_of_nonneg_right h8 hS
    _ = 8 * (2 ^ d + 4 ^ d) * η := by ring

/-- **The gate lemma** for the readings of events. -/
theorem exists_isGateBound (d : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ IsGateBound d K := by
  obtain ⟨C, hC0, hC⟩ := exists_isDisplayBound d
  have hK1 : 0 ≤ 8 + 9 * 2 ^ 12 * C := by
    have := mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 * 2 ^ 12) hC0
    linarith
  have hd0 : (0 : ℝ) ≤ 8 * (2 ^ d + 4 ^ d) := by positivity
  refine ⟨max (8 + 9 * 2 ^ 12 * C) (8 * (2 ^ d + 4 ^ d)), le_trans hK1 (le_max_left _ _),
    fun μ hμ c η hη0 htag hnbr j₁ j₂ j₃ ea eb ec h₁ h₂ h₃ h₄ h₅ => ?_⟩
  by_cases hη : η ≤ 1 / 8
  · have := hC.abs_gate_le_of_le hC0 hμ hη0 hη htag hnbr h₁ h₂ h₃ h₄ h₅
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη0)
  · have := abs_gate_le_of_gt hμ (not_le.mp hη) ea eb ec
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hη0)

end Pure

/-! ### The constraints of the machine are small -/

section Machine

variable {V : Type*} [Fintype V] {k d hd gd : ℕ} (G : GateProgram V k)
  (L : Layout V k d hd gd G.prods.length) (t : ℝ) {μ : Cube (d + 12) → ℝ}

/-- The tag constraints are within `η`. -/
theorem abs_tag_le (hμ : ∑ y, μ y = 1) (τ : Cube d) :
    |reading d (evSet (τ, univ)) μ - 1| ≤ resMax (machineForms G L) t μ := by
  have h := abs_eval_le_resMax G L (tagConstr_mem G L τ) t hμ
  rw [eval_tagConstr] at h
  exact h

/-- The neighbour constraints at the display centers are within `η`. -/
theorem abs_nbr_le (hμ : ∑ y, μ y = 1) (D : Disp k hd gd) (i : Fin d) (j : Fin 12) :
    |reading d (evSet (L.center D, bitSet j)) μ -
      reading d (evSet (Function.update (L.center D) i (!L.center D i), bitSet j)) μ| ≤
      resMax (machineForms G L) t μ := by
  have h := abs_eval_le_resMax G L (nbrConstr_mem G L D i j) t hμ
  rw [eval_nbrConstr] at h
  exact h

open ExtSlot in
/-- The first register constraint `9 gᵢ - vᵢ - 8 x` is within `η`. -/
theorem abs_reg_g_le (hμ : ∑ y, μ y = 1) (i : Fin k) :
    |9 * reading d (evSet (L.slotEv (reg i 0))) μ - reading d (L.S (G.reg i)) μ -
      8 * reading d (L.S G.scale) μ| ≤ resMax (machineForms G L) t μ := by
  have h := (forall_regConstrs_iff t (fun e => reading d (evSet e) μ) G L i
    (fun r => |r| ≤ resMax (machineForms G L) t μ)).1
      (fun a ha => abs_eval_le_resMax G L (regConstrs_subset G L i a ha) t hμ)
  exact h.1

open ExtSlot in
/-- The second register constraint `9 pᵢ - x` is within `η`. -/
theorem abs_reg_p_le (hμ : ∑ y, μ y = 1) (i : Fin k) :
    |9 * reading d (evSet (L.slotEv (reg i 2))) μ - reading d (L.S G.scale) μ| ≤
      resMax (machineForms G L) t μ := by
  have h := (forall_regConstrs_iff t (fun e => reading d (evSet e) μ) G L i
    (fun r => |r| ≤ resMax (machineForms G L) t μ)).1
      (fun a ha => abs_eval_le_resMax G L (regConstrs_subset G L i a ha) t hμ)
  exact h.2

/-- The atom constraints are within `η`. -/
theorem abs_atom_le (hμ : ∑ y, μ y = 1) (i : Fin k) (y : Cube 12) :
    |720 * reading d (evSet (L.regCenter i, {y})) μ -
      ∑ a ∈ range 6, ∑ j ∈ range 10,
        (combCoeff y a j : ℝ) * reading d (evSet (L.slotEv (ExtSlot.mono i a j))) μ| ≤
      resMax (machineForms G L) t μ := by
  have h := abs_eval_le_resMax G L (atomConstr_mem G L i y) t hμ
  rw [eval_atomConstr] at h
  exact h

/-- **Range** of the slot readings. -/
theorem reading_slotEv_mem (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 12))))
    (s : ExtSlot V k) :
    0 ≤ reading d (evSet (L.slotEv s)) μ ∧
      reading d (evSet (L.slotEv s)) μ ≤ 1 + resMax (machineForms G L) t μ := by
  have hsum : ∑ y, μ y = 1 := sum_eq_one_of_mem_closure hμ
  exact reading_evSet_mem (fun y => nonneg_of_mem_closure hμ y) (L.slotEv s)
    (abs_tag_le G L t hsum (L.slotEv s).1)

/-- **Range** of the user readings, as in the machine statement. -/
theorem reading_S_mem (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 12)))) (v : V) :
    0 ≤ reading d (L.S v) μ ∧
      reading d (L.S v) μ ≤ 1 + 2 ^ d * resMax (machineForms G L) t μ := by
  have h := reading_slotEv_mem G L t hμ (ExtSlot.user v)
  have hη : resMax (machineForms G L) t μ ≤ 2 ^ d * resMax (machineForms G L) t μ :=
    le_mul_of_one_le_left (resMax_nonneg _ _ _) (one_le_pow₀ one_le_two)
  exact ⟨h.1, h.2.trans (by linarith)⟩

/-- **Products**: every product `(a, b, c)` of the extended program holds within `K η`. -/
theorem IsGateBound.abs_extProd_le {K : ℝ} (hK : IsGateBound d K)
    (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 12)))) (e : ExtProd G.prods.length k) :
    |reading d (evSet (L.slotEv (extProd G e).2.2)) μ -
      reading d (evSet (L.slotEv (extProd G e).1)) μ *
        reading d (evSet (L.slotEv (extProd G e).2.1)) μ| ≤
      K * resMax (machineForms G L) t μ := by
  have hsum : ∑ y, μ y = 1 := sum_eq_one_of_mem_closure hμ
  have hF := (forall_gateConstrs_iff t (fun e => reading d (evSet e) μ) G L e
    (fun r => |r| ≤ resMax (machineForms G L) t μ)).1
      (fun a ha => abs_eval_le_resMax G L (gateConstrs_subset G L e a ha) t hsum)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hF
  refine hK μ hμ (L.gateCenter e) (resMax (machineForms G L) t μ) (resMax_nonneg _ _ _)
    (fun τ => abs_tag_le G L t hsum τ)
    (fun i j => abs_nbr_le G L t hsum (.inr (.inr (L.gate e).1)) i j)
    (gateBit (L.gate e).2 0) (gateBit (L.gate e).2 1) (gateBit (L.gate e).2 2)
    (L.slotEv (extProd G e).1) (L.slotEv (extProd G e).2.1) (L.slotEv (extProd G e).2.2)
    h₁ h₂ h₃ h₄ h₅

/-- **Display** of a register: for `η ≤ 1/8`, the readings `ℓ(Wᵢ, {y})` are within `C η` of a
law of `U(B₁₂)`. -/
theorem IsDisplayBound.exists_reg {C : ℝ} (hC : IsDisplayBound d C)
    (hμ : μ ∈ closure (finiteImageLaws (Cube (d + 12))))
    (hη : resMax (machineForms G L) t μ ≤ 1 / 8) (i : Fin k) :
    ∃ ν ∈ closure (finiteImageLaws (Cube 12)), ∀ y,
      |reading d (evSet (L.regCenter i, {y})) μ - ν y| ≤ C * resMax (machineForms G L) t μ := by
  have hsum : ∑ y, μ y = 1 := sum_eq_one_of_mem_closure hμ
  exact hC μ hμ (L.regCenter i) (resMax (machineForms G L) t μ) (resMax_nonneg _ _ _) hη
    (fun τ => abs_tag_le G L t hsum τ)
    (fun i' j => abs_nbr_le G L t hsum (.inl i) i' j)

end Machine

end PosetLaws.Undecidability.GateMachine
