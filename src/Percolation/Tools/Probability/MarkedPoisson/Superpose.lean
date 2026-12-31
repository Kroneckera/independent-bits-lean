/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.MarkedPoisson.Word

/-!
# Superposition and splitting of marked words

Permutation-invariant word functionals admit superposition of independent
intensities and splitting at label-dependent mark thresholds.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- **Poisson superposition**: for nonnegative rates `r₁`, `r₂`, the marked Poisson process of
rate `r₁ + r₂` has the exact law of appending independent processes of rates `r₁` and `r₂`. -/
theorem poissonLIntegral_superpose {E : Type*} [Fintype E] {r₁ r₂ : E → ℝ}
    (hr₁ : ∀ e, 0 ≤ r₁ e) (hr₂ : ∀ e, 0 ≤ r₂ e)
    {F : List (E × ℝ) → ℝ≥0∞}
    (hFperm : ∀ w₁ w₂ : List (E × ℝ), w₁.Perm w₂ → F w₁ = F w₂)
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable (fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k)))) :
    poissonLIntegral (fun e => r₁ e + r₂ e) F =
      poissonLIntegral r₁ fun w₁ => poissonLIntegral r₂ fun w₂ => F (w₁ ++ w₂) := by
  have hsum_r : ∑ e, (r₁ e + r₂ e) = (∑ e, r₁ e) + (∑ e, r₂ e) := Finset.sum_add_distrib
  have hterm : ∀ m : ℕ,
      ENNReal.ofReal (Real.exp (-∑ e, (r₁ e + r₂ e)) / (m.factorial : ℝ)) *
        ∑ π : Fin m → E, ENNReal.ofReal (∏ k, (r₁ (π k) + r₂ (π k))) *
          ∫⁻ u : Fin m → ℝ, F (List.ofFn fun k => (π k, u k)) ∂unitCubeMeas m =
      ∑ q ∈ Finset.range (m + 1),
        ENNReal.ofReal (Real.exp (-∑ e, r₁ e) / (q.factorial : ℝ)) *
          (ENNReal.ofReal (Real.exp (-∑ e, r₂ e) / ((m - q).factorial : ℝ)) *
            ∑ ρ₁ : Fin q → E, ENNReal.ofReal (∏ i, r₁ (ρ₁ i)) *
              ∑ ρ₂ : Fin (m - q) → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
                ∫⁻ u₁ : Fin q → ℝ, ∫⁻ u₂ : Fin (m - q) → ℝ,
                  F (List.ofFn (fun i => (ρ₁ i, u₁ i)) ++
                    List.ofFn (fun j => (ρ₂ j, u₂ j)))
                      ∂unitCubeMeas (m - q) ∂unitCubeMeas q) := by
    intro m
    have hexp_prod : ∀ π : Fin m → E,
        ENNReal.ofReal (∏ k, (r₁ (π k) + r₂ (π k))) =
          ∑ S : Finset (Fin m),
            ENNReal.ofReal (∏ k ∈ S, r₁ (π k)) * ENNReal.ofReal (∏ k ∈ Sᶜ, r₂ (π k)) := fun π => by
      rw [Finset.prod_add, ENNReal.ofReal_sum_of_nonneg (fun S _ => mul_nonneg
        (Finset.prod_nonneg fun k _ => hr₁ _) (Finset.prod_nonneg fun k _ => hr₂ _))]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter,
        ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => hr₁ _)]
    have hsplit : ∑ π : Fin m → E, ENNReal.ofReal (∏ k, (r₁ (π k) + r₂ (π k))) *
          ∫⁻ u : Fin m → ℝ, F (List.ofFn fun k => (π k, u k)) ∂unitCubeMeas m =
        ∑ S : Finset (Fin m),
          ∑ ρ₁ : Fin S.card → E, ENNReal.ofReal (∏ i, r₁ (ρ₁ i)) *
            ∑ ρ₂ : Fin (m - S.card) → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
              ∫⁻ u₁ : Fin S.card → ℝ, ∫⁻ u₂ : Fin (m - S.card) → ℝ,
                F (List.ofFn (fun i => (ρ₁ i, u₁ i)) ++
                  List.ofFn (fun j => (ρ₂ j, u₂ j)))
                    ∂unitCubeMeas (m - S.card) ∂unitCubeMeas S.card := by
      simp_rw [hexp_prod, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      let eSum := subsetSumEquiv S
      let ePi : (Fin S.card → E) × (Fin (m - S.card) → E) ≃ (Fin m → E) :=
        { toFun := fun p k => Sum.elim p.1 p.2 (eSum.symm k)
          invFun := fun π => (fun i => π (eSum (Sum.inl i)), fun j => π (eSum (Sum.inr j)))
          left_inv := fun ⟨ρ₁, ρ₂⟩ => by ext k <;> simp
          right_inv := fun π => by
            ext k; cases h : eSum.symm k with
            | inl i =>
              have hk : eSum (Sum.inl i) = k := by rw [← h, Equiv.apply_symm_apply]
              dsimp only; rw [h]; simp [hk]
            | inr j =>
              have hk : eSum (Sum.inr j) = k := by rw [← h, Equiv.apply_symm_apply]
              dsimp only; rw [h]; simp [hk] }
      rw [← Equiv.sum_comp ePi, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ρ₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ₂ _ => ?_
      have hprod1 : ∏ k ∈ S, r₁ (ePi (ρ₁, ρ₂) k) = ∏ i : Fin S.card, r₁ (ρ₁ i) := by
        rw [prod_subsetSumEquiv_in S]; simp [ePi, eSum]
      have hprod2 : ∏ k ∈ Sᶜ, r₂ (ePi (ρ₁, ρ₂) k) = ∏ j : Fin (m - S.card), r₂ (ρ₂ j) := by
        rw [prod_subsetSumEquiv_out S]; simp [ePi, eSum]
      rw [hprod1, hprod2, mul_assoc]
      congr 2
      rw [lintegral_unitCubeMeas_sumEquiv eSum (hFm m (ePi (ρ₁, ρ₂)))]
      refine lintegral_congr fun u₁ => lintegral_congr fun u₂ => ?_
      apply hFperm
      simpa [ePi] using list_ofFn_perm_append_of_equiv eSum
        (fun k => (ePi (ρ₁, ρ₂) k, Sum.elim u₁ u₂ (eSum.symm k)))
    rw [hsplit, ← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin m) => S.card)
      (fun S _ => Finset.mem_range.2 (Nat.lt_succ_of_le (by
        simpa [Fintype.card_fin] using Finset.card_le_univ S))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqm : q ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
    have hcard_fib : (Finset.univ.filter fun S : Finset (Fin m) => S.card = q).card =
        m.choose q := by
      have hps : (Finset.univ.filter fun S : Finset (Fin m) => S.card = q) =
          (Finset.univ : Finset (Fin m)).powersetCard q := by
        ext S; simp [Finset.mem_powersetCard]
      rw [hps, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcongr : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = q),
        (∑ ρ₁ : Fin S.card → E, ENNReal.ofReal (∏ i, r₁ (ρ₁ i)) *
          ∑ ρ₂ : Fin (m - S.card) → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
            ∫⁻ u₁ : Fin S.card → ℝ, ∫⁻ u₂ : Fin (m - S.card) → ℝ,
              F (List.ofFn (fun i => (ρ₁ i, u₁ i)) ++
                List.ofFn (fun j => (ρ₂ j, u₂ j)))
                  ∂unitCubeMeas (m - S.card) ∂unitCubeMeas S.card) =
        ∑ ρ₁ : Fin q → E, ENNReal.ofReal (∏ i, r₁ (ρ₁ i)) *
          ∑ ρ₂ : Fin (m - q) → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
            ∫⁻ u₁ : Fin q → ℝ, ∫⁻ u₂ : Fin (m - q) → ℝ,
              F (List.ofFn (fun i => (ρ₁ i, u₁ i)) ++
                List.ofFn (fun j => (ρ₂ j, u₂ j)))
                  ∂unitCubeMeas (m - q) ∂unitCubeMeas q := fun S hS => by
      have hSq : S.card = q := (Finset.mem_filter.1 hS).2
      subst hSq; rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_fib, nsmul_eq_mul,
      ← mul_assoc, hsum_r, poisson_choose_coeff hqm, mul_assoc]
  conv_lhs => unfold poissonLIntegral
  simp_rw [hterm]
  simpa [List.map_id'] using
    poissonLIntegral_assemble_split r₁ r₂ hFm (fun _ x => x) (fun _ x => x)
      (fun _ => measurable_id) (fun _ => measurable_id)

/-! ### Per-edge mark splitting at thresholds `t : E → [0, 1]` -/

/-- Change of variables from a positive interval to the unit interval. -/
theorem lintegral_Ioo_scale {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in Set.Ioo (0 : ℝ) c, g x =
      ENNReal.ofReal c * ∫⁻ y in Set.Ioo (0 : ℝ) 1, g (c * y) := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have hmap := lintegral_map (μ := volume) (f := Set.indicator (Set.Ioo (0 : ℝ) c) g)
    (hg.indicator measurableSet_Ioo) (measurable_const_mul c)
  rw [Real.map_volume_mul_left hc.ne', abs_of_pos (inv_pos.2 hc), lintegral_smul_measure] at hmap
  have heq : (fun y : ℝ => Set.indicator (Set.Ioo (0 : ℝ) c) g (c * y)) =
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun y => g (c * y)) := by
    funext y
    have hmem : c * y ∈ Set.Ioo (0 : ℝ) c ↔ y ∈ Set.Ioo (0 : ℝ) 1 := by
      simp only [Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ => ⟨(mul_pos_iff_of_pos_left hc).1 h1, by nlinarith⟩,
        fun ⟨h1, h2⟩ => ⟨mul_pos hc h1, by nlinarith⟩⟩
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.2 hy)]
    · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.1 hy)]
  rw [heq] at hmap
  rw [← hmap, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
    ENNReal.ofReal_one, one_mul]

private theorem lintegral_Ioo_split {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in Set.Ioo (0 : ℝ) 1, g x =
      (ENNReal.ofReal (1 - c) * ∫⁻ y in Set.Ioo (0 : ℝ) 1, g (c + (1 - c) * y)) +
        (ENNReal.ofReal c * ∫⁻ y in Set.Ioo (0 : ℝ) 1, g (c * y)) := by
  have hlo : ∫⁻ x in Set.Ioo (0 : ℝ) c, g x =
      ENNReal.ofReal c * ∫⁻ y in Set.Ioo (0 : ℝ) 1, g (c * y) := by
    rcases hc0.eq_or_lt with rfl | hpos
    · simp
    · exact lintegral_Ioo_scale hpos hg
  have hhi : ∫⁻ x in Set.Ioo c 1, g x =
      ENNReal.ofReal (1 - c) * ∫⁻ y in Set.Ioo (0 : ℝ) 1, g (c + (1 - c) * y) := by
    rcases hc1.eq_or_lt with rfl | hlt
    · simp
    · have hpos : 0 < 1 - c := sub_pos.2 hlt
      have hshift : ∫⁻ x in Set.Ioo c 1, g x = ∫⁻ z in Set.Ioo (0 : ℝ) (1 - c), g (c + z) := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_add_left_eq_self (Set.indicator (Set.Ioo c 1) g) c]
        refine lintegral_congr fun z => ?_
        have hmem : c + z ∈ Set.Ioo c 1 ↔ z ∈ Set.Ioo (0 : ℝ) (1 - c) := by
          simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        by_cases hz : z ∈ Set.Ioo (0 : ℝ) (1 - c)
        · simp [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.2 hz)]
        · simp [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt hmem.1 hz)]
      rw [hshift]
      exact lintegral_Ioo_scale hpos (hg.comp (measurable_const_add c))
  have hae : (Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) c ∪ Set.Ioo c 1 := by
    have hdiff : ((Set.Ioo (0 : ℝ) 1) \ (Set.Ioo (0 : ℝ) c ∪ Set.Ioo c 1)) ⊆ ({c} : Set ℝ) := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or, not_and, not_lt] at hx
      simp only [Set.mem_singleton_iff]
      by_cases hxc : c < x
      · linarith [hx.2.2 hxc, hx.1.2]
      · linarith [hx.2.1 hx.1.1]
    have hsub : Set.Ioo (0 : ℝ) c ∪ Set.Ioo c 1 ⊆ Set.Ioo (0 : ℝ) 1 := by
      rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    change volume {x : ℝ | ¬((x ∈ Set.Ioo (0 : ℝ) 1) ↔
      (x ∈ Set.Ioo (0 : ℝ) c ∪ Set.Ioo c 1))} = 0
    refine measure_mono_null (fun x hx => ?_) (measure_singleton c)
    by_cases h1 : x ∈ Set.Ioo (0 : ℝ) 1
    · exact hdiff ⟨h1, fun h2 => hx ⟨fun _ => h2, fun _ => h1⟩⟩
    · exfalso; exact hx ⟨fun h => absurd h h1, fun h => absurd (hsub h) h1⟩
  conv_lhs =>
    rw [Measure.restrict_congr_set hae, Measure.restrict_union
      (Set.disjoint_left.2 fun x h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Ioo,
      lintegral_add_measure]
  rw [hlo, hhi, add_comm]

private theorem lintegral_unitCubeMeas_split_coord {m : ℕ} (j : Fin m) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {G : (Fin m → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ u : Fin m → ℝ, G u ∂unitCubeMeas m =
      ENNReal.ofReal (1 - c) *
        ∫⁻ u : Fin m → ℝ, G (Function.update u j (c + (1 - c) * u j)) ∂unitCubeMeas m +
      ENNReal.ofReal c *
        ∫⁻ u : Fin m → ℝ, G (Function.update u j (c * u j)) ∂unitCubeMeas m := by
  have hcard_c : ({j} : Finset (Fin m))ᶜ.card = m - 1 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  let eC : Fin (m - 1) ≃ {k : Fin m // k ≠ j} :=
    (Fintype.equivFinOfCardEq (by
      have h1 : Fintype.card {k : Fin m // k ≠ j} =
          Fintype.card {k : Fin m // k ∈ ({j} : Finset (Fin m))ᶜ} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
      rw [h1, Fintype.card_coe, hcard_c])).symm
  let eJ : Fin 1 ⊕ Fin (m - 1) ≃ Fin m :=
    { toFun := Sum.elim (fun _ => j) (fun i => (eC i).val)
      invFun := fun k => if hk : k = j then Sum.inl 0 else Sum.inr (eC.symm ⟨k, hk⟩)
      left_inv := fun x => by
        cases x with
        | inl i => fin_cases i; simp
        | inr i => simp [(eC i).property]
      right_inv := fun k => by by_cases hk : k = j <;> simp [hk] }
  have hupd : ∀ (f : ℝ → ℝ) (u₁ : Fin 1 → ℝ) (u₂ : Fin (m - 1) → ℝ),
      Function.update (fun k => Sum.elim u₁ u₂ (eJ.symm k)) j
        (f (Sum.elim u₁ u₂ (eJ.symm j))) =
      fun k => Sum.elim (fun _ => f (u₁ 0)) u₂ (eJ.symm k) := by
    intro f u₁ u₂; funext k
    by_cases hk : k = j
    · subst hk; simp [eJ]
    · simp [eJ, hk]
  have h1 : ∀ (H : (Fin m → ℝ) → ℝ≥0∞), Measurable H →
      ∫⁻ u : Fin m → ℝ, H u ∂unitCubeMeas m =
        ∫⁻ u₂ : Fin (m - 1) → ℝ, (∫⁻ x in Set.Ioo (0 : ℝ) 1,
          H (fun k => Sum.elim (fun _ => x) u₂ (eJ.symm k))) ∂unitCubeMeas (m - 1) := by
    intro H hH
    rw [lintegral_unitCubeMeas_sumEquiv eJ hH]
    have hm1 : Measurable (fun p : (Fin 1 → ℝ) × (Fin (m - 1) → ℝ) =>
        H (fun k => Sum.elim p.1 p.2 (eJ.symm k))) := by
      refine hH.comp (Measurable.of_eval fun k => ?_)
      cases eJ.symm k with
      | inl i => exact (measurable_pi_apply i).comp measurable_fst
      | inr i => exact (measurable_pi_apply i).comp measurable_snd
    rw [lintegral_lintegral_swap hm1.aemeasurable]
    refine lintegral_congr fun u₂ => ?_
    have hmp : MeasurePreserving (fun u₁ : Fin 1 → ℝ => u₁ 0)
        (unitCubeMeas 1) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => volume.restrict (Set.Ioo (0 : ℝ) 1)) 0
    have hm_x : Measurable fun x : ℝ => H (fun k => Sum.elim (fun _ => x) u₂ (eJ.symm k)) := by
      refine hH.comp (Measurable.of_eval fun k => ?_)
      cases eJ.symm k <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · exact measurable_id
      · exact measurable_const
    rw [← hmp.lintegral_comp hm_x]
    refine lintegral_congr fun u₁ => ?_
    congr 1; funext k
    cases eJ.symm k with
    | inl i => fin_cases i; rfl
    | inr i => rfl
  have hG_hi : Measurable fun u : Fin m → ℝ =>
      G (Function.update u j (c + (1 - c) * u j)) :=
    hG.comp (Measurable.of_eval fun k => by
      by_cases hk : k = j
      · subst hk; simp only [Function.update_self]
        exact measurable_const.add (measurable_const.mul (measurable_pi_apply k))
      · simp only [Function.update_of_ne hk]; exact measurable_pi_apply k)
  have hG_lo : Measurable fun u : Fin m → ℝ => G (Function.update u j (c * u j)) :=
    hG.comp (Measurable.of_eval fun k => by
      by_cases hk : k = j
      · subst hk; simp only [Function.update_self]
        exact measurable_const.mul (measurable_pi_apply k)
      · simp only [Function.update_of_ne hk]; exact measurable_pi_apply k)
  rw [h1 G hG, h1 _ hG_hi, h1 _ hG_lo]
  have hml_hi : Measurable fun u₂ : Fin (m - 1) → ℝ =>
      ∫⁻ x in Set.Ioo (0 : ℝ) 1,
        G (Function.update (fun k => Sum.elim (fun _ => x) u₂ (eJ.symm k)) j
          (c + (1 - c) * Sum.elim (fun _ => x) u₂ (eJ.symm j))) := by
    have hm_pair : Measurable fun p : (Fin (m - 1) → ℝ) × ℝ =>
        G (Function.update (fun k => Sum.elim (fun _ => p.2) p.1 (eJ.symm k)) j
          (c + (1 - c) * Sum.elim (fun _ => p.2) p.1 (eJ.symm j))) := by
      refine hG_hi.comp (Measurable.of_eval fun k => ?_)
      cases eJ.symm k with
      | inl _ => exact measurable_snd
      | inr i => exact (measurable_pi_apply i).comp measurable_fst
    exact hm_pair.lintegral_prod_right'
  rw [← lintegral_const_mul _ hml_hi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (hml_hi.const_mul _)]
  refine lintegral_congr fun u₂ => ?_
  have hgx : Measurable fun x : ℝ => G (fun k => Sum.elim (fun _ => x) u₂ (eJ.symm k)) := by
    refine hG.comp (Measurable.of_eval fun k => ?_)
    cases eJ.symm k <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact measurable_id
    · exact measurable_const
  rw [lintegral_Ioo_split hc0 hc1 hgx]
  congr 1
  · congr 1; refine lintegral_congr fun x => ?_
    rw [hupd (fun y => c + (1 - c) * y) (fun _ => x) u₂]
  · congr 1; refine lintegral_congr fun x => ?_
    rw [hupd (fun y => c * y) (fun _ => x) u₂]

private theorem lintegral_unitCubeMeas_split_coords {m : ℕ} (c : Fin m → ℝ)
    (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1)
    {G : (Fin m → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ u : Fin m → ℝ, G u ∂unitCubeMeas m =
      ∑ S : Finset (Fin m),
        ENNReal.ofReal (∏ k ∈ S, (1 - c k)) * ENNReal.ofReal (∏ k ∈ Sᶜ, c k) *
          ∫⁻ u : Fin m → ℝ, G (fun k => if k ∈ S then c k + (1 - c k) * u k else c k * u k)
            ∂unitCubeMeas m := by
  suffices h : ∀ (T : Finset (Fin m)) (G : (Fin m → ℝ) → ℝ≥0∞), Measurable G →
      ∫⁻ u : Fin m → ℝ, G u ∂unitCubeMeas m =
        ∑ S ∈ T.powerset,
          ENNReal.ofReal (∏ k ∈ S, (1 - c k)) * ENNReal.ofReal (∏ k ∈ T \ S, c k) *
            ∫⁻ u : Fin m → ℝ,
              G (fun k => if k ∈ T then (if k ∈ S then c k + (1 - c k) * u k else c k * u k)
                else u k) ∂unitCubeMeas m by
    have h1 := h Finset.univ G hG
    rw [Finset.powerset_univ] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [Finset.sdiff_eq_inter_compl]
  intro T
  induction T using Finset.induction_on with
  | empty => intro G _; simp
  | insert j T hj ih =>
    intro G hG
    have hG_hi : Measurable fun u : Fin m → ℝ =>
        G (Function.update u j (c j + (1 - c j) * u j)) :=
      hG.comp (Measurable.of_eval fun k => by
        by_cases hk : k = j
        · subst hk; simp only [Function.update_self]
          exact measurable_const.add (measurable_const.mul (measurable_pi_apply k))
        · simp only [Function.update_of_ne hk]; exact measurable_pi_apply k)
    have hG_lo : Measurable fun u : Fin m → ℝ => G (Function.update u j (c j * u j)) :=
      hG.comp (Measurable.of_eval fun k => by
        by_cases hk : k = j
        · subst hk; simp only [Function.update_self]
          exact measurable_const.mul (measurable_pi_apply k)
        · simp only [Function.update_of_ne hk]; exact measurable_pi_apply k)
    rw [lintegral_unitCubeMeas_split_coord j (hc0 j) (hc1 j) hG, ih _ hG_hi, ih _ hG_lo,
      Finset.mul_sum, Finset.mul_sum, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.2 fun S hS hS' => by
        rcases Finset.mem_image.1 hS' with ⟨S', _, rfl⟩
        exact hj (Finset.mem_powerset.1 hS (Finset.mem_insert_self j S'))),
      Finset.sum_image (fun S₁ hS₁ S₂ hS₂ heq => by
        have h1 : j ∉ S₁ := fun h => hj (Finset.mem_powerset.1 hS₁ h)
        have h2 : j ∉ S₂ := fun h => hj (Finset.mem_powerset.1 hS₂ h)
        have := congrArg (fun X => X.erase j) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hjS : j ∉ S := fun h => hj (Finset.mem_powerset.1 hS h)
      have hsdiff : insert j T \ S = insert j (T \ S) := Finset.insert_sdiff_of_notMem T hjS
      have hjTS : j ∉ T \ S := fun h => hj (Finset.mem_sdiff.1 h).1
      rw [hsdiff, Finset.prod_insert hjTS, ENNReal.ofReal_mul (hc0 j)]
      have harg : ∀ u : Fin m → ℝ,
          Function.update
            (fun k => if k ∈ T then (if k ∈ S then c k + (1 - c k) * u k else c k * u k) else u k)
            j (c j * (if j ∈ T then (if j ∈ S then c j + (1 - c j) * u j else c j * u j)
              else u j)) =
          fun k => if k ∈ insert j T then
            (if k ∈ S then c k + (1 - c k) * u k else c k * u k) else u k := by
        intro u; funext k
        by_cases hkj : k = j
        · subst hkj; simp [hj, hjS]
        · simp [hkj]
      simp_rw [harg]
      ring
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hjS : j ∉ S := fun h => hj (Finset.mem_powerset.1 hS h)
      have hsdiff : insert j T \ insert j S = T \ S := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hk, hns⟩
          · exact absurd (Or.inl rfl) hns
          · exact ⟨hk, fun h => hns (Or.inr h)⟩
        · rintro ⟨hk, hns⟩
          refine ⟨Or.inr hk, ?_⟩
          rintro (rfl | h)
          · exact hj hk
          · exact hns h
      rw [hsdiff, Finset.prod_insert hjS, ENNReal.ofReal_mul (sub_nonneg.2 (hc1 j))]
      have harg : ∀ u : Fin m → ℝ,
          Function.update
            (fun k => if k ∈ T then (if k ∈ S then c k + (1 - c k) * u k else c k * u k) else u k)
            j (c j + (1 - c j) *
              (if j ∈ T then (if j ∈ S then c j + (1 - c j) * u j else c j * u j) else u j)) =
          fun k => if k ∈ insert j T then
            (if k ∈ insert j S then c k + (1 - c k) * u k else c k * u k) else u k := by
        intro u; funext k
        by_cases hkj : k = j
        · subst hkj; simp [hj]
        · simp [hkj]
      simp_rw [harg]
      ring

/-- **Simultaneous per-edge mark splitting**: for any rates `r ≥ 0` and per-edge thresholds
`t : E → [0, 1]`, a marked Poisson process of rate `r` splits into two independent marked Poisson
processes of rates `(1 - t e) * r e` (marks mapped to `(t e, 1)`) and `t e * r e` (marks mapped
to `(0, t e)`). -/
theorem poissonLIntegral_split_marks {E : Type*} [Fintype E] {r t : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (ht0 : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1)
    {F : List (E × ℝ) → ℝ≥0∞}
    (hFperm : ∀ w₁ w₂ : List (E × ℝ), w₁.Perm w₂ → F w₁ = F w₂)
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable (fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k)))) :
    poissonLIntegral r F =
      poissonLIntegral (fun e => (1 - t e) * r e) fun w_hi =>
        poissonLIntegral (fun e => t e * r e) fun w_lo =>
          F (w_hi.map (fun p => (p.1, t p.1 + (1 - t p.1) * p.2)) ++
            w_lo.map (fun p => (p.1, t p.1 * p.2))) := by
  let r₁ : E → ℝ := fun e => (1 - t e) * r e
  let r₂ : E → ℝ := fun e => t e * r e
  have hsum_r : ∑ e, r e = (∑ e, r₁ e) + (∑ e, r₂ e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by dsimp only [r₁, r₂]; ring
  have hterm : ∀ m : ℕ,
      ENNReal.ofReal (Real.exp (-∑ e, r e) / (m.factorial : ℝ)) *
        ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
          ∫⁻ u : Fin m → ℝ, F (List.ofFn fun k => (π k, u k)) ∂unitCubeMeas m =
      ∑ q ∈ Finset.range (m + 1),
        ENNReal.ofReal (Real.exp (-∑ e, r₁ e) / (q.factorial : ℝ)) *
          (ENNReal.ofReal (Real.exp (-∑ e, r₂ e) / ((m - q).factorial : ℝ)) *
            ∑ ρ₁ : Fin q → E, ENNReal.ofReal (∏ i, r₁ (ρ₁ i)) *
              ∑ ρ₂ : Fin (m - q) → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
                ∫⁻ u₁ : Fin q → ℝ, ∫⁻ u₂ : Fin (m - q) → ℝ,
                  F (List.ofFn (fun i => (ρ₁ i, t (ρ₁ i) + (1 - t (ρ₁ i)) * u₁ i)) ++
                    List.ofFn (fun j => (ρ₂ j, t (ρ₂ j) * u₂ j)))
                      ∂unitCubeMeas (m - q) ∂unitCubeMeas q) := by
    intro m
    have hsplit : ∑ π : Fin m → E, ENNReal.ofReal (∏ k, r (π k)) *
          ∫⁻ u : Fin m → ℝ, F (List.ofFn fun k => (π k, u k)) ∂unitCubeMeas m =
        ∑ S : Finset (Fin m),
          ∑ ρ₁ : Fin S.card → E, ENNReal.ofReal (∏ i, r₁ (ρ₁ i)) *
            ∑ ρ₂ : Fin (m - S.card) → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
              ∫⁻ u₁ : Fin S.card → ℝ, ∫⁻ u₂ : Fin (m - S.card) → ℝ,
                F (List.ofFn (fun i => (ρ₁ i, t (ρ₁ i) + (1 - t (ρ₁ i)) * u₁ i)) ++
                  List.ofFn (fun j => (ρ₂ j, t (ρ₂ j) * u₂ j)))
                    ∂unitCubeMeas (m - S.card) ∂unitCubeMeas S.card := by
      have hcoord : ∀ π : Fin m → E,
          ENNReal.ofReal (∏ k, r (π k)) *
            ∫⁻ u : Fin m → ℝ, F (List.ofFn fun k => (π k, u k)) ∂unitCubeMeas m =
          ∑ S : Finset (Fin m),
            ENNReal.ofReal (∏ k ∈ S, r₁ (π k)) * ENNReal.ofReal (∏ k ∈ Sᶜ, r₂ (π k)) *
              ∫⁻ u : Fin m → ℝ,
                F (List.ofFn fun k => (π k,
                  if k ∈ S then t (π k) + (1 - t (π k)) * u k else t (π k) * u k))
                    ∂unitCubeMeas m := fun π => by
        rw [lintegral_unitCubeMeas_split_coords (fun k => t (π k)) (fun k => ht0 _) (fun k => ht1 _)
          (hFm m π), Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← mul_assoc]
        congr 1
        have hpr : ∏ k : Fin m, r (π k) = (∏ k ∈ S, r (π k)) * (∏ k ∈ Sᶜ, r (π k)) := by
          rw [← Finset.prod_compl_mul_prod S, mul_comm]
        rw [hpr, ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => hr _),
          show ENNReal.ofReal (∏ k ∈ S, r (π k)) * ENNReal.ofReal (∏ k ∈ Sᶜ, r (π k)) *
            (ENNReal.ofReal (∏ k ∈ S, (1 - t (π k))) * ENNReal.ofReal (∏ k ∈ Sᶜ, t (π k))) =
            (ENNReal.ofReal (∏ k ∈ S, (1 - t (π k))) * ENNReal.ofReal (∏ k ∈ S, r (π k))) *
            (ENNReal.ofReal (∏ k ∈ Sᶜ, t (π k)) * ENNReal.ofReal (∏ k ∈ Sᶜ, r (π k))) by ring,
          ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => sub_nonneg.2 (ht1 _)),
          ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => ht0 _),
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      simp_rw [hcoord]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      let eSum := subsetSumEquiv S
      let ePi : (Fin S.card → E) × (Fin (m - S.card) → E) ≃ (Fin m → E) :=
        { toFun := fun p k => Sum.elim p.1 p.2 (eSum.symm k)
          invFun := fun π => (fun i => π (eSum (Sum.inl i)), fun j => π (eSum (Sum.inr j)))
          left_inv := fun ⟨ρ₁, ρ₂⟩ => by ext k <;> simp
          right_inv := fun π => by
            ext k; cases h : eSum.symm k with
            | inl i =>
              have hk : eSum (Sum.inl i) = k := by rw [← h, Equiv.apply_symm_apply]
              dsimp only; rw [h]; simp [hk]
            | inr j =>
              have hk : eSum (Sum.inr j) = k := by rw [← h, Equiv.apply_symm_apply]
              dsimp only; rw [h]; simp [hk] }
      rw [← Equiv.sum_comp ePi, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ρ₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ₂ _ => ?_
      have hprod1 : ∏ k ∈ S, r₁ (ePi (ρ₁, ρ₂) k) = ∏ i : Fin S.card, r₁ (ρ₁ i) := by
        rw [prod_subsetSumEquiv_in S]; simp [ePi, eSum]
      have hprod2 : ∏ k ∈ Sᶜ, r₂ (ePi (ρ₁, ρ₂) k) = ∏ j : Fin (m - S.card), r₂ (ρ₂ j) := by
        rw [prod_subsetSumEquiv_out S]; simp [ePi, eSum]
      rw [hprod1, hprod2, mul_assoc]
      congr 2
      have hmS : Measurable fun u : Fin m → ℝ =>
          F (List.ofFn fun k => (ePi (ρ₁, ρ₂) k,
            if k ∈ S then t (ePi (ρ₁, ρ₂) k) + (1 - t (ePi (ρ₁, ρ₂) k)) * u k
            else t (ePi (ρ₁, ρ₂) k) * u k)) := by
        refine (hFm m (ePi (ρ₁, ρ₂))).comp (Measurable.of_eval fun k => ?_)
        by_cases hk : k ∈ S <;> simp only [hk, ↓reduceIte]
        · exact measurable_const.add (measurable_const.mul (measurable_pi_apply k))
        · exact measurable_const.mul (measurable_pi_apply k)
      rw [lintegral_unitCubeMeas_sumEquiv eSum hmS]
      refine lintegral_congr fun u₁ => lintegral_congr fun u₂ => ?_
      apply hFperm
      have hp := list_ofFn_perm_append_of_equiv eSum
        (fun k => (ePi (ρ₁, ρ₂) k,
          if k ∈ S then t (ePi (ρ₁, ρ₂) k) + (1 - t (ePi (ρ₁, ρ₂) k)) * Sum.elim u₁ u₂ (eSum.symm k)
          else t (ePi (ρ₁, ρ₂) k) * Sum.elim u₁ u₂ (eSum.symm k)))
      refine hp.trans (List.Perm.of_eq ?_)
      congr 1 <;> congr 1 <;> funext x
      · simp [ePi, eSum, subsetSumEquiv_inl_mem S x]
      · simp [ePi, eSum, subsetSumEquiv_inr_notMem S x]
    rw [hsplit, ← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin m) => S.card)
      (fun S _ => Finset.mem_range.2 (Nat.lt_succ_of_le (by
        simpa [Fintype.card_fin] using Finset.card_le_univ S))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqm : q ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hq)
    have hcard_fib : (Finset.univ.filter fun S : Finset (Fin m) => S.card = q).card =
        m.choose q := by
      have hps : (Finset.univ.filter fun S : Finset (Fin m) => S.card = q) =
          (Finset.univ : Finset (Fin m)).powersetCard q := by
        ext S; simp [Finset.mem_powersetCard]
      rw [hps, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcongr : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card = q),
        (∑ ρ₁ : Fin S.card → E, ENNReal.ofReal (∏ i, r₁ (ρ₁ i)) *
          ∑ ρ₂ : Fin (m - S.card) → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
            ∫⁻ u₁ : Fin S.card → ℝ, ∫⁻ u₂ : Fin (m - S.card) → ℝ,
              F (List.ofFn (fun i => (ρ₁ i, t (ρ₁ i) + (1 - t (ρ₁ i)) * u₁ i)) ++
                List.ofFn (fun j => (ρ₂ j, t (ρ₂ j) * u₂ j)))
                  ∂unitCubeMeas (m - S.card) ∂unitCubeMeas S.card) =
        ∑ ρ₁ : Fin q → E, ENNReal.ofReal (∏ i, r₁ (ρ₁ i)) *
          ∑ ρ₂ : Fin (m - q) → E, ENNReal.ofReal (∏ j, r₂ (ρ₂ j)) *
            ∫⁻ u₁ : Fin q → ℝ, ∫⁻ u₂ : Fin (m - q) → ℝ,
              F (List.ofFn (fun i => (ρ₁ i, t (ρ₁ i) + (1 - t (ρ₁ i)) * u₁ i)) ++
                List.ofFn (fun j => (ρ₂ j, t (ρ₂ j) * u₂ j)))
                  ∂unitCubeMeas (m - q) ∂unitCubeMeas q := fun S hS => by
      have hSq : S.card = q := (Finset.mem_filter.1 hS).2
      subst hSq; rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_fib, nsmul_eq_mul,
      ← mul_assoc, hsum_r, poisson_choose_coeff hqm, mul_assoc]
  conv_lhs => unfold poissonLIntegral
  simp_rw [hterm]
  exact poissonLIntegral_assemble_split r₁ r₂ hFm
    (fun e x => t e + (1 - t e) * x) (fun e x => t e * x)
    (fun e => measurable_const.add (measurable_const.mul measurable_id))
    (fun e => measurable_const.mul measurable_id)

end ProbabilityTheory
