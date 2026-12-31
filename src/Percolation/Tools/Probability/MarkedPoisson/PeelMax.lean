/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Tools.Probability.MarkedPoisson.Superpose

/-!
# Peeling the largest mark

The largest mark leaves a rescaled Poisson word below it. The empty word is
accounted for separately.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

private theorem lintegral_unitCubeMeas_scale_Ioo {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w in Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) s), G w ∂unitCubeMeas n =
      ENNReal.ofReal (s ^ n) * ∫⁻ v : Fin n → ℝ, G (fun j => s * v j) ∂unitCubeMeas n := by
  induction n with
  | zero =>
    have hpi0 : Set.pi Set.univ (fun _ : Fin 0 => Set.Ioo (0 : ℝ) s) = Set.univ := by
      ext v; simp
    rw [hpi0, Measure.restrict_univ, pow_zero, ENNReal.ofReal_one, one_mul]
    refine lintegral_congr fun v => congrArg G (funext fun j => Fin.elim0 j)
  | succ n ih =>
    let e0 : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
      { toFun := Sum.elim (fun _ => 0) Fin.succ
        invFun := Fin.cases (Sum.inl 0) Sum.inr
        left_inv := fun x => by cases x with | inl i => fin_cases i; rfl | inr j => rfl
        right_inv := fun k => by refine Fin.cases rfl (fun _ => rfl) k }
    have hm_set : MeasurableSet (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Ioo (0 : ℝ) s) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hcons : ∀ (u₁ : Fin 1 → ℝ) (u₂ : Fin n → ℝ),
        (fun k : Fin (n + 1) => Sum.elim u₁ u₂ (e0.symm k)) = Fin.cons (u₁ 0) u₂ := by
      intro u₁ u₂; funext k; refine Fin.cases rfl (fun _ => rfl) k
    have hmp1 : MeasurePreserving (fun u₁ : Fin 1 → ℝ => u₁ 0)
        (unitCubeMeas 1) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => volume.restrict (Set.Ioo (0 : ℝ) 1)) 0
    have hm_cons : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
      refine Measurable.of_eval fun k => ?_
      refine Fin.cases ?_ (fun j => ?_) k
      · change Measurable fun p : ℝ × (Fin n → ℝ) => p.1; fun_prop
      · change Measurable fun p : ℝ × (Fin n → ℝ) => p.2 j; fun_prop
    have hL : ∫⁻ w in Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Ioo (0 : ℝ) s), G w
          ∂unitCubeMeas (n + 1) =
        ∫⁻ x in Set.Ioo (0 : ℝ) s,
          ∫⁻ u₂ in Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) s),
            G (Fin.cons x u₂) ∂unitCubeMeas n := by
      rw [← lintegral_indicator hm_set, lintegral_unitCubeMeas_sumEquiv e0 (hG.indicator hm_set)]
      simp_rw [hcons]
      have hm_out : Measurable fun x : ℝ =>
          ∫⁻ u₂ : Fin n → ℝ, Set.indicator (Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) s) G
            (Fin.cons x u₂) ∂unitCubeMeas n :=
        ((hG.indicator hm_set).comp hm_cons).lintegral_prod_right'
      rw [hmp1.lintegral_comp hm_out, ← lintegral_indicator measurableSet_Ioo]
      rw [show ∫⁻ x in Set.Ioo (0 : ℝ) s,
            ∫⁻ u₂ in Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) s),
              G (Fin.cons x u₂) ∂unitCubeMeas n =
          ∫⁻ x, Set.indicator (Set.Ioo (0 : ℝ) s) (fun x =>
            ∫⁻ u₂ in Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) s),
              G (Fin.cons x u₂) ∂unitCubeMeas n) x ∂volume from
        (lintegral_indicator measurableSet_Ioo _).symm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) s
      · have hx1 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hs1⟩
        simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx1]
        rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
        refine lintegral_congr fun u₂ => ?_
        have hmem : Fin.cons x u₂ ∈ Set.pi Set.univ (fun _ : Fin (n + 1) => Set.Ioo (0 : ℝ) s) ↔
            u₂ ∈ Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) s) := by
          simp only [Set.mem_pi, Set.mem_univ, true_implies]
          exact ⟨fun h j => h j.succ, fun h k => Fin.cases hx h k⟩
        by_cases hu₂ : u₂ ∈ Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) s)
        · simp [Set.indicator_of_mem hu₂, Set.indicator_of_mem (hmem.2 hu₂)]
        · simp [Set.indicator_of_notMem hu₂, Set.indicator_of_notMem (mt hmem.1 hu₂)]
      · simp only [Set.indicator_of_notMem hx]
        by_cases hx1 : x ∈ Set.Ioo (0 : ℝ) 1
        · simp only [Set.indicator_of_mem hx1]
          have h0 : ∀ u₂ : Fin n → ℝ,
              Set.indicator (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Ioo (0 : ℝ) s) G
                (Fin.cons x u₂) = 0 := fun u₂ =>
            Set.indicator_of_notMem (fun h => hx ((Set.mem_pi.1 h) 0 (Set.mem_univ 0))) _
          simp [h0]
        · simp [Set.indicator_of_notMem hx1]
    have hR : ∫⁻ v : Fin (n + 1) → ℝ, G (fun j => s * v j) ∂unitCubeMeas (n + 1) =
        ∫⁻ y in Set.Ioo (0 : ℝ) 1,
          ∫⁻ v₂ : Fin n → ℝ, G (Fin.cons (s * y) (fun j => s * v₂ j)) ∂unitCubeMeas n := by
      have hm_s : Measurable fun v : Fin (n + 1) → ℝ => G (fun j => s * v j) :=
        hG.comp (Measurable.of_eval fun k => measurable_const.mul (measurable_pi_apply k))
      rw [lintegral_unitCubeMeas_sumEquiv e0 hm_s]
      have hcs : ∀ (u₁ : Fin 1 → ℝ) (u₂ : Fin n → ℝ),
          (fun j : Fin (n + 1) => s * Sum.elim u₁ u₂ (e0.symm j)) =
          fun j => s * Fin.cons (α := fun _ => ℝ) (u₁ 0) u₂ j := fun u₁ u₂ => by
        funext j; congr 1; exact congrFun (hcons u₁ u₂) j
      simp_rw [hcs]
      have hm_out : Measurable fun y : ℝ =>
          ∫⁻ v₂ : Fin n → ℝ, G (fun j => s * Fin.cons (α := fun _ => ℝ) y v₂ j) ∂unitCubeMeas n :=
        (hm_s.comp hm_cons).lintegral_prod_right'
      rw [hmp1.lintegral_comp hm_out]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y _ => lintegral_congr fun v₂ => ?_
      congr 1; funext k; refine Fin.cases rfl (fun _ => rfl) k
    rw [hL, hR]
    have hinner : ∀ x : ℝ,
        ∫⁻ u₂ in Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) s),
          G (Fin.cons x u₂) ∂unitCubeMeas n =
        ENNReal.ofReal (s ^ n) *
          ∫⁻ v₂ : Fin n → ℝ, G (Fin.cons x (fun j => s * v₂ j)) ∂unitCubeMeas n := fun x =>
      ih (hG.comp (Measurable.of_eval fun k =>
        Fin.cases measurable_const (fun j => measurable_pi_apply j) k))
    simp_rw [hinner]
    have hm_in : Measurable fun x : ℝ =>
        ∫⁻ v₂ : Fin n → ℝ, G (Fin.cons x (fun j => s * v₂ j)) ∂unitCubeMeas n := by
      have hm_cs : Measurable fun p : ℝ × (Fin n → ℝ) =>
          Fin.cons (α := fun _ => ℝ) p.1 (fun j => s * p.2 j) := by
        refine Measurable.of_eval fun k => ?_
        refine Fin.cases ?_ (fun j => ?_) k
        · change Measurable fun p : ℝ × (Fin n → ℝ) => p.1; fun_prop
        · change Measurable fun p : ℝ × (Fin n → ℝ) => s * p.2 j; fun_prop
      exact (hG.comp hm_cs).lintegral_prod_right'
    rw [lintegral_const_mul _ hm_in, lintegral_Ioo_scale hs0 hm_in, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hs0.le n), ← pow_succ]

private theorem measure_unitCubeMeas_eq_coord_zero {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    unitCubeMeas m {u : Fin m → ℝ | u i = u j} = 0 := by
  have hm : MeasurableSet {u : Fin m → ℝ | u i = u j} :=
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  have hcard : ({i} : Finset (Fin m))ᶜ.card = m - 1 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  let eC : Fin (m - 1) ≃ {k : Fin m // k ≠ i} :=
    (Fintype.equivFinOfCardEq (by
      have h1 : Fintype.card {k : Fin m // k ≠ i} =
          Fintype.card {k : Fin m // k ∈ ({i} : Finset (Fin m))ᶜ} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
      rw [h1, Fintype.card_coe, hcard])).symm
  let eI : Fin 1 ⊕ Fin (m - 1) ≃ Fin m :=
    { toFun := Sum.elim (fun _ => i) (fun r => (eC r).val)
      invFun := fun k => if hk : k = i then Sum.inl 0 else Sum.inr (eC.symm ⟨k, hk⟩)
      left_inv := fun x => by
        cases x with
        | inl r => fin_cases r; simp
        | inr r => simp [(eC r).property]
      right_inv := fun k => by by_cases hk : k = i <;> simp [hk] }
  rw [← lintegral_indicator_one hm]
  have h1eq : (1 : (Fin m → ℝ) → ℝ≥0∞) = fun _ => 1 := rfl
  rw [h1eq, lintegral_unitCubeMeas_sumEquiv eI ((measurable_const (a := (1 : ℝ≥0∞))).indicator hm)]
  have hm_pair : Measurable fun p : (Fin 1 → ℝ) × (Fin (m - 1) → ℝ) =>
      Set.indicator {u : Fin m → ℝ | u i = u j} (fun _ => (1 : ℝ≥0∞))
        (fun k => Sum.elim p.1 p.2 (eI.symm k)) := by
    refine ((measurable_const (a := (1 : ℝ≥0∞))).indicator hm).comp (Measurable.of_eval fun k => ?_)
    cases eI.symm k with
    | inl r => exact (measurable_pi_apply r).comp measurable_fst
    | inr r => exact (measurable_pi_apply r).comp measurable_snd
  rw [lintegral_lintegral_swap hm_pair.aemeasurable]
  have h0 : ∀ u₂ : Fin (m - 1) → ℝ,
      ∫⁻ u₁ : Fin 1 → ℝ,
        Set.indicator {u : Fin m → ℝ | u i = u j} (fun _ => (1 : ℝ≥0∞))
          (fun k => Sum.elim u₁ u₂ (eI.symm k)) ∂unitCubeMeas 1 = 0 := by
    intro u₂
    let y : ℝ := u₂ (eC.symm ⟨j, hij.symm⟩)
    have hmp : MeasurePreserving (fun u₁ : Fin 1 → ℝ => u₁ 0)
        (unitCubeMeas 1) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => volume.restrict (Set.Ioo (0 : ℝ) 1)) 0
    have heq : (fun u₁ : Fin 1 → ℝ =>
        Set.indicator {u : Fin m → ℝ | u i = u j} (fun _ => (1 : ℝ≥0∞))
          (fun k => Sum.elim u₁ u₂ (eI.symm k))) =
        fun u₁ : Fin 1 → ℝ => Set.indicator ({y} : Set ℝ) (fun _ => (1 : ℝ≥0∞)) (u₁ 0) := by
      funext u₁
      simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_singleton_iff, eI,
        Equiv.coe_fn_symm_mk, ↓reduceDIte, Sum.elim_inl, hij.symm, Sum.elim_inr, y]
    rw [heq, hmp.lintegral_comp ((measurable_const (a := (1 : ℝ≥0∞))).indicator
        (measurableSet_singleton y)),
      lintegral_indicator_const (measurableSet_singleton y),
      Measure.restrict_apply (measurableSet_singleton y),
      measure_mono_null Set.inter_subset_left (measure_singleton y), mul_zero]
  simp [h0]

private theorem lintegral_unitCubeMeas_peel_max {n : ℕ}
    {G : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (hGsym : ∀ (σ : Equiv.Perm (Fin (n + 1))) (u : Fin (n + 1) → ℝ), G (u ∘ σ) = G u) :
    ∫⁻ u : Fin (n + 1) → ℝ, G u ∂unitCubeMeas (n + 1) =
      ((n + 1 : ℕ) : ℝ≥0∞) *
        ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ n) *
          ∫⁻ v : Fin n → ℝ, G (Fin.cons s (fun j => s * v j)) ∂unitCubeMeas n := by
  let D : Fin (n + 1) → Set (Fin (n + 1) → ℝ) := fun i =>
    {u | ∀ j : Fin (n + 1), j ≠ i → u j < u i}
  have hDm : ∀ i, MeasurableSet (D i) := fun i => by
    have heq : D i = ⋂ j : Fin (n + 1), ⋂ (_ : j ≠ i), {u : Fin (n + 1) → ℝ | u j < u i} := by
      ext u; simp [D]
    rw [heq]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  have hdisj : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun u hi hj => ?_
    exact lt_asymm (hi j hij.symm) (hj i hij)
  have hcov : (⋃ i : Fin (n + 1), D i) =ᵐ[unitCubeMeas (n + 1)] Set.univ := by
    have hnull : unitCubeMeas (n + 1) (⋃ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2},
        {u : Fin (n + 1) → ℝ | u p.val.1 = u p.val.2}) = 0 :=
      measure_iUnion_null fun p => measure_unitCubeMeas_eq_coord_zero p.property
    change unitCubeMeas (n + 1) {u | ¬(u ∈ ⋃ i : Fin (n + 1), D i ↔ u ∈ Set.univ)} = 0
    refine measure_mono_null (fun u hu => ?_) hnull
    have hnot : u ∉ ⋃ i : Fin (n + 1), D i := fun h => hu ⟨fun _ => trivial, fun _ => h⟩
    obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
    by_contra hnoeq
    apply hnot
    refine Set.mem_iUnion.2 ⟨i, fun j hji => ?_⟩
    have hle : u j ≤ u i := hmax j (Finset.mem_univ j)
    refine lt_of_le_of_ne hle fun heq => hnoeq ?_
    exact Set.mem_iUnion.2 ⟨⟨(j, i), hji⟩, heq⟩
  rw [← setLIntegral_univ, ← setLIntegral_congr hcov,
    lintegral_iUnion hDm hdisj, tsum_fintype]
  have hsame : ∀ i : Fin (n + 1), ∫⁻ u in D i, G u ∂unitCubeMeas (n + 1) =
      ∫⁻ u in D 0, G u ∂unitCubeMeas (n + 1) := by
    intro i
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
    let eσ : (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ
    have hmp : MeasurePreserving eσ (unitCubeMeas (n + 1)) (unitCubeMeas (n + 1)) := by
      unfold unitCubeMeas
      exact MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin (n + 1) => volume.restrict (Set.Ioo (0 : ℝ) 1)) σ
    have heσ : ∀ (u : Fin (n + 1) → ℝ) (k : Fin (n + 1)), eσ u k = u (σ.symm k) := fun u k => by
      change Equiv.piCongrLeft (fun _ => ℝ) σ u k = u (σ.symm k)
      simpa using Equiv.piCongrLeft_apply (fun _ => ℝ) σ u k
    have hpre : eσ ⁻¹' D i = D 0 := by
      ext u; simp only [Set.mem_preimage, D, Set.mem_ofPred_eq, heσ]
      constructor
      · intro h j hj0
        have h' := h (σ j) (fun heq => hj0 (σ.injective (by simpa [σ] using heq)))
        simpa [σ] using h'
      · intro h j hji
        have h' := h (σ.symm j) (fun heq => hji (by simpa [σ] using congrArg σ heq))
        simpa [σ] using h'
    rw [← lintegral_indicator (hDm i), ← hmp.lintegral_comp (hG.indicator (hDm i)),
      ← lintegral_indicator (hDm 0)]
    refine lintegral_congr fun u => ?_
    have hmem : eσ u ∈ D i ↔ u ∈ D 0 := by rw [← hpre]; rfl
    have heval : G (eσ u) = G u := by
      have : eσ u = u ∘ σ.symm := funext (heσ u)
      rw [this, hGsym σ.symm u]
    by_cases hu : u ∈ D 0
    · simp [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.2 hu), heval]
    · simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.1 hu)]
  simp_rw [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  let e0 : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl 0) Sum.inr
      left_inv := fun x => by cases x with | inl i => fin_cases i; rfl | inr j => rfl
      right_inv := fun k => by refine Fin.cases rfl (fun _ => rfl) k }
  rw [← lintegral_indicator (hDm 0),
    lintegral_unitCubeMeas_sumEquiv e0 (hG.indicator (hDm 0))]
  have hmp1 : MeasurePreserving (fun u₁ : Fin 1 → ℝ => u₁ 0)
      (unitCubeMeas 1) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => volume.restrict (Set.Ioo (0 : ℝ) 1)) 0
  have hcons : ∀ (u₁ : Fin 1 → ℝ) (u₂ : Fin n → ℝ),
      (fun k : Fin (n + 1) => Sum.elim u₁ u₂ (e0.symm k)) = Fin.cons (u₁ 0) u₂ := by
    intro u₁ u₂; funext k; refine Fin.cases rfl (fun _ => rfl) k
  simp_rw [hcons]
  have hm_outer : Measurable fun s : ℝ =>
      ∫⁻ u₂ : Fin n → ℝ, Set.indicator (D 0) G (Fin.cons s u₂) ∂unitCubeMeas n := by
    have hm_cons : Measurable fun p : ℝ × (Fin n → ℝ) =>
        Fin.cons (α := fun _ => ℝ) p.1 p.2 := by
      refine Measurable.of_eval fun k => ?_
      refine Fin.cases ?_ (fun j => ?_) k
      · change Measurable fun p : ℝ × (Fin n → ℝ) => p.1; fun_prop
      · change Measurable fun p : ℝ × (Fin n → ℝ) => p.2 j; fun_prop
    exact ((hG.indicator (hDm 0)).comp hm_cons).lintegral_prod_right'
  rw [hmp1.lintegral_comp hm_outer]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hset : {u₂ : Fin n → ℝ | Fin.cons s u₂ ∈ D 0} =
      Set.pi Set.univ (fun _ : Fin n => Set.Iio s) := by
    ext u₂; simp only [Set.mem_ofPred_eq, D, Set.mem_pi, Set.mem_univ, Set.mem_Iio, true_implies]
    exact ⟨fun h j => h j.succ (Fin.succ_ne_zero j), fun h k hk => by
      cases k using Fin.cases with
      | zero => exact absurd rfl hk
      | succ j => exact h j⟩
  have hae_pos : ∀ᵐ u₂ ∂unitCubeMeas n, ∀ j : Fin n, 0 < u₂ j := by
    rw [ae_all_iff]
    intro j
    have hmpj := MeasureTheory.measurePreserving_eval
      (fun _ : Fin n => volume.restrict (Set.Ioo (0 : ℝ) 1)) j
    have hm_npos : MeasurableSet {x : ℝ | ¬(0 < x)} :=
      (measurableSet_lt measurable_const measurable_id).compl
    have hnull : (volume.restrict (Set.Ioo (0 : ℝ) 1)) {x : ℝ | ¬(0 < x)} = 0 := by
      rw [Measure.restrict_apply hm_npos]
      have : {x : ℝ | ¬(0 < x)} ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 h2 _; exact h1 h2
      rw [this, measure_empty]
    change unitCubeMeas n (Function.eval j ⁻¹' {x : ℝ | ¬(0 < x)}) = 0
    unfold unitCubeMeas
    exact (hmpj.measure_preimage hm_npos.nullMeasurableSet).trans hnull
  have hind_ae : (fun u₂ : Fin n → ℝ => Set.indicator (D 0) G (Fin.cons s u₂)) =ᵐ[unitCubeMeas n]
      Set.indicator (Set.pi Set.univ fun _ : Fin n => Set.Ioo (0 : ℝ) s)
        (fun u₂ => G (Fin.cons s u₂)) := by
    filter_upwards [hae_pos] with u₂ hu₂
    have hmem : Fin.cons s u₂ ∈ D 0 ↔ u₂ ∈ Set.pi Set.univ fun _ : Fin n => Set.Ioo (0 : ℝ) s := by
      change u₂ ∈ {u₂ : Fin n → ℝ | Fin.cons s u₂ ∈ D 0} ↔ _
      rw [hset]
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iio, Set.mem_Ioo, true_implies]
      exact ⟨fun h j => ⟨hu₂ j, h j⟩, fun h j => (h j).2⟩
    by_cases h : Fin.cons s u₂ ∈ D 0
    · simp [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.1 h)]
    · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.2 h)]
  rw [lintegral_congr_ae hind_ae,
    lintegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)]
  have hGs : Measurable fun u₂ : Fin n → ℝ => G (Fin.cons s u₂) :=
    hG.comp (Measurable.of_eval fun k =>
      Fin.cases measurable_const (fun j => measurable_pi_apply j) k)
  exact lintegral_unitCubeMeas_scale_Ioo hs.1 hs.2.le hGs

private theorem lintegral_cons_scaled {E : Type*} [Fintype E] [DecidableEq E] {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (A : Finset E) {c : ℝ} (hcpos : 0 < c)
    {F : List (E × ℝ) → ℝ≥0∞}
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable (fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k)))) (n : ℕ) (t : ℝ) :
    let rA : E → ℝ := fun e => if e ∈ A then r e else 0
    let G : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun u =>
      ∑ π : Fin (n + 1) → E, ENNReal.ofReal (∏ k, c * rA (π k)) *
        F (List.ofFn fun k => (π k, c * u k))
    ∫⁻ v : Fin n → ℝ, G (Fin.cons (t / c) fun j => (t / c) * v j) ∂unitCubeMeas n =
      ∑ e ∈ A, ENNReal.ofReal (c * r e) *
        ∑ ρ : Fin n → E, ENNReal.ofReal (∏ j, c * rA (ρ j)) *
          ∫⁻ v : Fin n → ℝ,
            F ((e, t) :: (List.ofFn fun j => (ρ j, v j)).map fun p => (p.1, t * p.2))
              ∂unitCubeMeas n := by
  intro rA G
  dsimp only [G]
  have hm_v : Measurable fun v : Fin n → ℝ =>
      (fun k : Fin (n + 1) =>
        c * Fin.cons (α := fun _ => ℝ) (t / c) (fun j => (t / c) * v j) k) := by
    refine Measurable.of_eval fun k => ?_
    refine Fin.cases ?_ (fun j => ?_) k
    · change Measurable fun _ : Fin n → ℝ => c * (t / c); fun_prop
    · change Measurable fun v : Fin n → ℝ => c * ((t / c) * v j); fun_prop
  rw [lintegral_finsetSum Finset.univ
    (f := fun (π : Fin (n + 1) → E) (v : Fin n → ℝ) =>
      ENNReal.ofReal (∏ k, c * rA (π k)) *
        F (List.ofFn fun k =>
          (π k, c * Fin.cons (α := fun _ => ℝ) (t / c) (fun j => (t / c) * v j) k)))
    fun π _ => ((hFm (n + 1) π).comp hm_v).const_mul _]
  let eSplit : E × (Fin n → E) ≃ (Fin (n + 1) → E) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun π => (π 0, fun j => π j.succ)
      left_inv := fun ⟨e, ρ⟩ => by ext <;> simp
      right_inv := fun π => by ext k; refine Fin.cases rfl (fun _ => rfl) k }
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  have hzero : ∀ e : E, e ∉ A →
      ∑ ρ : Fin n → E, ∫⁻ v : Fin n → ℝ,
        ENNReal.ofReal (∏ k : Fin (n + 1), c * rA (eSplit (e, ρ) k)) *
          F (List.ofFn fun k : Fin (n + 1) =>
            (eSplit (e, ρ) k,
              c * Fin.cons (α := fun _ => ℝ) (t / c) (fun j => (t / c) * v j) k))
              ∂unitCubeMeas n = 0 := fun e he => by
    refine Finset.sum_eq_zero fun ρ _ => ?_
    have h0 : ∏ k : Fin (n + 1), c * rA (eSplit (e, ρ) k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) (by simp [eSplit, rA, he])
    simp [h0]
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun e _ he => hzero e he)]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hpr : ∏ k : Fin (n + 1), c * rA (eSplit (e, ρ) k) =
      (c * r e) * ∏ j : Fin n, c * rA (ρ j) := by
    rw [Fin.prod_univ_succ]; simp [eSplit, rA, he]
  rw [hpr, ENNReal.ofReal_mul (mul_nonneg hcpos.le (hr e)), mul_assoc]
  congr 2
  refine lintegral_congr fun v => ?_
  rw [List.ofFn_succ]
  have hct : c * (t / c) = t := mul_div_cancel₀ t hcpos.ne'
  have hctv : ∀ j : Fin n, c * ((t / c) * v j) = t * v j := fun j => by rw [← mul_assoc, hct]
  simp [eSplit, hct, hctv, List.map_ofFn, Function.comp_def]

private theorem peel_max_term {E : Type*} [Fintype E] [DecidableEq E] {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (A : Finset E) {c : ℝ} (hcpos : 0 < c)
    {F : List (E × ℝ) → ℝ≥0∞}
    (hFperm : ∀ w₁ w₂ : List (E × ℝ), w₁.Perm w₂ → F w₁ = F w₂)
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable (fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k)))) (n : ℕ) :
    let rA : E → ℝ := fun e => if e ∈ A then r e else 0
    let R_A : ℝ := ∑ e ∈ A, r e
    ENNReal.ofReal (Real.exp (-∑ f : E, c * rA f) / ((n + 1).factorial : ℝ)) *
      ∑ π : Fin (n + 1) → E, ENNReal.ofReal (∏ k, c * rA (π k)) *
        ∫⁻ u : Fin (n + 1) → ℝ, F ((List.ofFn fun k => (π k, u k)).map fun p => (p.1, c * p.2))
          ∂unitCubeMeas (n + 1) =
    ∑ e ∈ A, ∫⁻ t in Set.Ioo (0 : ℝ) c,
      ENNReal.ofReal (r e * Real.exp (-(c - t) * R_A)) *
        (ENNReal.ofReal (Real.exp (-∑ f, t * rA f) / (n.factorial : ℝ)) *
          ∑ ρ : Fin n → E, ENNReal.ofReal (∏ j, t * rA (ρ j)) *
            ∫⁻ v : Fin n → ℝ,
              F ((e, t) :: (List.ofFn fun j => (ρ j, v j)).map fun p => (p.1, t * p.2))
                ∂unitCubeMeas n) := by
  intro rA R_A
  have hsum_rA : ∑ e : E, rA e = R_A := by simp [rA, R_A, Finset.sum_ite_mem]
  have hsum_crA : ∑ e : E, c * rA e = c * R_A := by rw [← Finset.mul_sum, hsum_rA]
  have hrA0 : ∀ e, 0 ≤ rA e := fun e => by dsimp only [rA]; split_ifs <;> [exact hr e; exact le_rfl]
  let G : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun u =>
    ∑ π : Fin (n + 1) → E, ENNReal.ofReal (∏ k, c * rA (π k)) *
      F (List.ofFn fun k => (π k, c * u k))
  have hGm : Measurable G := Finset.measurable_sum _ fun π _ =>
    ((hFm (n + 1) π).comp (Measurable.of_eval fun k =>
      measurable_const.mul (measurable_pi_apply k))).const_mul _
  have hGsym : ∀ (σ : Equiv.Perm (Fin (n + 1))) (u : Fin (n + 1) → ℝ), G (u ∘ σ) = G u := by
    intro σ u
    dsimp only [G]
    let eσ : (Fin (n + 1) → E) ≃ (Fin (n + 1) → E) :=
      { toFun := fun π => π ∘ σ
        invFun := fun π => π ∘ σ.symm
        left_inv := fun π => by ext k; simp
        right_inv := fun π => by ext k; simp }
    rw [← Equiv.sum_comp eσ]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hpr : ∏ k, c * rA (π (σ k)) = ∏ k, c * rA (π k) :=
      Fintype.prod_equiv σ _ _ fun _ => rfl
    rw [show eσ π = π ∘ σ from rfl]
    dsimp only [Function.comp_apply]
    rw [hpr]
    congr 1
    apply hFperm
    rw [← Multiset.coe_eq_coe]
    have hfin : ∀ (h : Fin (n + 1) → E × ℝ),
        ((List.ofFn h : List (E × ℝ)) : Multiset (E × ℝ)) =
          (Finset.univ : Finset (Fin (n + 1))).val.map h :=
      fun h => by rw [List.ofFn_eq_map]; rfl
    have hbij : (Finset.univ : Finset (Fin (n + 1))).val.map σ =
        (Finset.univ : Finset (Fin (n + 1))).val :=
      congrArg Finset.val (Finset.map_univ_equiv σ)
    have h1 := hfin (fun k => (π (σ k), c * u (σ k)))
    have h2 := hfin (fun k => (π k, c * u k))
    rw [h1, h2]
    conv_rhs => rw [← hbij]
    rw [Multiset.map_map]
    rfl
  have hpush_sum : ∑ π : Fin (n + 1) → E, ENNReal.ofReal (∏ k, c * rA (π k)) *
        ∫⁻ u : Fin (n + 1) → ℝ, F ((List.ofFn fun k => (π k, u k)).map fun p => (p.1, c * p.2))
          ∂unitCubeMeas (n + 1) = ∫⁻ u : Fin (n + 1) → ℝ, G u ∂unitCubeMeas (n + 1) := by
    dsimp only [G]
    rw [lintegral_finsetSum Finset.univ
      (f := fun (π : Fin (n + 1) → E) (u : Fin (n + 1) → ℝ) =>
        ENNReal.ofReal (∏ k, c * rA (π k)) * F (List.ofFn fun k => (π k, c * u k)))
      fun π _ => ((hFm (n + 1) π).comp (Measurable.of_eval fun k =>
        measurable_const.mul (measurable_pi_apply k))).const_mul _]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; refine lintegral_congr fun u => ?_
    simp [List.map_ofFn, Function.comp_def]
  rw [hpush_sum, lintegral_unitCubeMeas_peel_max hGm hGsym, ← mul_assoc]
  have hfac : ENNReal.ofReal (Real.exp (-∑ f : E, c * rA f) / ((n + 1).factorial : ℝ)) *
      ((n + 1 : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-c * R_A) / (n.factorial : ℝ)) := by
    rw [hsum_crA, neg_mul, ← ENNReal.ofReal_natCast (n + 1),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
  rw [hfac]
  have hm_t : Measurable fun t : ℝ =>
      ENNReal.ofReal ((t / c) ^ n) *
        ∫⁻ v : Fin n → ℝ, G (Fin.cons (t / c) fun j => (t / c) * v j) ∂unitCubeMeas n := by
    refine (Measurable.ennreal_ofReal ((measurable_id.div_const c).pow_const n)).mul ?_
    have hm_map : Measurable fun p : ℝ × (Fin n → ℝ) =>
        Fin.cons (α := fun _ => ℝ) (p.1 / c) (fun j => (p.1 / c) * p.2 j) := by
      refine Measurable.of_eval fun k => ?_
      refine Fin.cases ?_ (fun j => ?_) k
      · change Measurable fun p : ℝ × (Fin n → ℝ) => p.1 / c; fun_prop
      · change Measurable fun p : ℝ × (Fin n → ℝ) => (p.1 / c) * p.2 j; fun_prop
    exact (hGm.comp hm_map).lintegral_prod_right'
  have hchg : ∫⁻ s in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (s ^ n) *
        ∫⁻ v : Fin n → ℝ, G (Fin.cons s fun j => s * v j) ∂unitCubeMeas n =
      ENNReal.ofReal c⁻¹ * ∫⁻ t in Set.Ioo (0 : ℝ) c,
        ENNReal.ofReal ((t / c) ^ n) *
          ∫⁻ v : Fin n → ℝ, G (Fin.cons (t / c) fun j => (t / c) * v j) ∂unitCubeMeas n := by
    rw [lintegral_Ioo_scale hcpos hm_t, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hcpos.le),
      inv_mul_cancel₀ hcpos.ne', ENNReal.ofReal_one, one_mul]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    simp [mul_div_cancel_left₀ _ hcpos.ne']
  rw [hchg, ← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  have hm_e : ∀ e : E, Measurable fun t : ℝ =>
      ENNReal.ofReal (r e * Real.exp (-(c - t) * R_A)) *
        (ENNReal.ofReal (Real.exp (-∑ f, t * rA f) / (n.factorial : ℝ)) *
          ∑ ρ : Fin n → E, ENNReal.ofReal (∏ j, t * rA (ρ j)) *
            ∫⁻ v : Fin n → ℝ,
              F ((e, t) :: (List.ofFn fun j => (ρ j, v j)).map fun p => (p.1, t * p.2))
                ∂unitCubeMeas n) := fun e => by
    refine (Measurable.ennreal_ofReal (measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.sub measurable_id).neg.mul measurable_const)))).mul ?_
    refine (Measurable.ennreal_ofReal ((Real.measurable_exp.comp
      (Finset.measurable_sum _ fun f _ =>
        measurable_id.mul measurable_const).neg).div_const _)).mul ?_
    refine Finset.measurable_sum _ fun ρ _ => ?_
    refine (Measurable.ennreal_ofReal (Finset.measurable_prod _ fun j _ =>
      measurable_id.mul measurable_const)).mul ?_
    have hm_map : Measurable fun p : ℝ × (Fin n → ℝ) =>
        Fin.cons (α := fun _ => ℝ) p.1 (fun j => p.1 * p.2 j) := by
      refine Measurable.of_eval fun k => ?_
      refine Fin.cases ?_ (fun j => ?_) k
      · change Measurable fun p : ℝ × (Fin n → ℝ) => p.1; fun_prop
      · change Measurable fun p : ℝ × (Fin n → ℝ) => p.1 * p.2 j; fun_prop
    have hconv : (fun t : ℝ => ∫⁻ v : Fin n → ℝ,
        F ((e, t) :: (List.ofFn fun j => (ρ j, v j)).map fun p => (p.1, t * p.2))
          ∂unitCubeMeas n) =
        fun t : ℝ => ∫⁻ v : Fin n → ℝ,
          F (List.ofFn fun k : Fin (n + 1) =>
            (Fin.cons (α := fun _ => E) e ρ k,
              Fin.cons (α := fun _ => ℝ) t (fun j => t * v j) k)) ∂unitCubeMeas n := by
      funext t; refine lintegral_congr fun v => ?_
      rw [List.ofFn_succ]; simp [List.map_ofFn, Function.comp_def]
    rw [hconv]
    exact ((hFm (n + 1) (Fin.cons (α := fun _ => E) e ρ)).comp hm_map).lintegral_prod_right'
  rw [← lintegral_finsetSum A fun e _ => hm_e e]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [lintegral_cons_scaled hr A hcpos hFm n t]
  have hmul_A : ∀ (x : ℝ≥0∞) (g : E → ℝ≥0∞), x * ∑ e ∈ A, g e = ∑ e ∈ A, x * g e :=
    fun x g => Finset.mul_sum A g x
  have hmul_rho : ∀ (x : ℝ≥0∞) (g : (Fin n → E) → ℝ≥0∞),
      x * ∑ ρ : Fin n → E, g ρ = ∑ ρ : Fin n → E, x * g ρ :=
    fun x g => Finset.mul_sum Finset.univ g x
  rw [hmul_A, hmul_A]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [hmul_rho, hmul_rho, hmul_rho, hmul_rho, hmul_rho]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hcoeff : ENNReal.ofReal (Real.exp (-c * R_A) / (n.factorial : ℝ)) * ENNReal.ofReal c⁻¹ *
      ENNReal.ofReal ((t / c) ^ n)
        * (ENNReal.ofReal (c * r e) * ENNReal.ofReal (∏ j, c * rA (ρ j))) =
      ENNReal.ofReal (r e * Real.exp (-(c - t) * R_A)) *
        (ENNReal.ofReal (Real.exp (-∑ f, t * rA f) / (n.factorial : ℝ)) *
          ENNReal.ofReal (∏ j, t * rA (ρ j))) := by
    have ht0 : 0 ≤ t := ht.1.le
    have h1 : 0 ≤ Real.exp (-c * R_A) / (n.factorial : ℝ) := by positivity
    have h2 : 0 ≤ c⁻¹ := inv_nonneg.2 hcpos.le
    have h3 : 0 ≤ (t / c) ^ n := pow_nonneg (div_nonneg ht0 hcpos.le) n
    have h4 : 0 ≤ c * r e := mul_nonneg hcpos.le (hr e)
    have h6 : 0 ≤ r e * Real.exp (-(c - t) * R_A) := mul_nonneg (hr e) (Real.exp_pos _).le
    have h7 : 0 ≤ Real.exp (-∑ f, t * rA f) / (n.factorial : ℝ) := by positivity
    rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2),
      ← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h1 h2) h3),
      ← ENNReal.ofReal_mul h7, ← ENNReal.ofReal_mul h6]
    congr 1
    have hsum_t : ∑ f : E, t * rA f = t * R_A := by rw [← Finset.mul_sum, hsum_rA]
    rw [hsum_t]
    have hexp : Real.exp (-c * R_A) = Real.exp (-(c - t) * R_A) * Real.exp (-(t * R_A)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpr_c : ∏ j : Fin n, c * rA (ρ j) = c ^ n * ∏ j : Fin n, rA (ρ j) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpr_t : ∏ j : Fin n, t * rA (ρ j) = t ^ n * ∏ j : Fin n, rA (ρ j) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hexp, hpr_c, hpr_t, div_pow]
    have hcn : c ^ n ≠ 0 := (pow_pos hcpos n).ne'
    have hfn : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hcpos.ne', hcn, hfn]
  calc ENNReal.ofReal (Real.exp (-c * R_A) / (n.factorial : ℝ)) * ENNReal.ofReal c⁻¹ *
        (ENNReal.ofReal ((t / c) ^ n) *
          (ENNReal.ofReal (c * r e) * (ENNReal.ofReal (∏ j, c * rA (ρ j)) *
            ∫⁻ v : Fin n → ℝ,
              F ((e, t) :: (List.ofFn fun j => (ρ j, v j)).map fun p => (p.1, t * p.2))
                ∂unitCubeMeas n)))
      = (ENNReal.ofReal (Real.exp (-c * R_A) / (n.factorial : ℝ)) * ENNReal.ofReal c⁻¹ *
          ENNReal.ofReal ((t / c) ^ n) *
            (ENNReal.ofReal (c * r e) * ENNReal.ofReal (∏ j, c * rA (ρ j)))) *
          ∫⁻ v : Fin n → ℝ,
            F ((e, t) :: (List.ofFn fun j => (ρ j, v j)).map fun p => (p.1, t * p.2))
              ∂unitCubeMeas n := by ring
    _ = ENNReal.ofReal (r e * Real.exp (-(c - t) * R_A)) *
          (ENNReal.ofReal (Real.exp (-∑ f, t * rA f) / (n.factorial : ℝ)) *
            (ENNReal.ofReal (∏ j, t * rA (ρ j)) *
              ∫⁻ v : Fin n → ℝ,
                F ((e, t) :: (List.ofFn fun j => (ρ j, v j)).map fun p => (p.1, t * p.2))
                  ∂unitCubeMeas n)) := by rw [hcoeff]; ring

/-- **Top-mark peeling on `(0, c)`**: for a finite subset `A : Finset E`, `rA e = if e ∈ A then r e
else 0`, and `c ≥ 0`, peeling off the maximum mark in `(0, c)` decomposes the marked Poisson
process of rate `c • rA` into the empty-word atom `exp (-c * R_A)` plus the integral over the top
atom `(e, t)` (`e ∈ A`, `t ∈ (0, c)`) and the independent residual Poisson process of rate `t • rA`
on `(0, t)`. -/
theorem poissonLIntegral_peel_max {E : Type*} [Fintype E] [DecidableEq E] {r : E → ℝ}
    (hr : ∀ e, 0 ≤ r e) (A : Finset E) {c : ℝ} (hc : 0 ≤ c)
    {F : List (E × ℝ) → ℝ≥0∞}
    (hFperm : ∀ w₁ w₂ : List (E × ℝ), w₁.Perm w₂ → F w₁ = F w₂)
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable (fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k)))) :
    let rA : E → ℝ := fun e => if e ∈ A then r e else 0
    let R_A : ℝ := ∑ e ∈ A, r e
    poissonLIntegral (fun e => c * rA e) (fun w => F (w.map fun p => (p.1, c * p.2))) =
      ENNReal.ofReal (Real.exp (-c * R_A)) * F [] +
        ∑ e ∈ A, ∫⁻ t in Set.Ioo (0 : ℝ) c,
          ENNReal.ofReal (r e * Real.exp (-(c - t) * R_A)) *
            poissonLIntegral (fun f => t * rA f)
              (fun w => F ((e, t) :: w.map fun p => (p.1, t * p.2))) := by
  intro rA R_A
  have hsum_rA : ∑ e : E, rA e = R_A := by simp [rA, R_A, Finset.sum_ite_mem]
  have hsum_crA : ∑ e : E, c * rA e = c * R_A := by rw [← Finset.mul_sum, hsum_rA]
  rcases hc.eq_or_lt with rfl | hcpos
  · simp only [zero_mul, neg_zero, Real.exp_zero, Set.Ioo_eq_empty_of_le le_rfl,
      Measure.restrict_empty, lintegral_zero_measure, Finset.sum_const_zero, add_zero,
      ENNReal.ofReal_one, one_mul]
    unfold poissonLIntegral
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have htail : ∀ n : ℕ,
        ENNReal.ofReal (Real.exp (-∑ _ : E, (0 : ℝ)) / ((n + 1).factorial : ℝ)) *
          ∑ π : Fin (n + 1) → E, ENNReal.ofReal (∏ _ : Fin (n + 1), (0 : ℝ)) *
            ∫⁻ u : Fin (n + 1) → ℝ, F ((List.ofFn fun k => (π k, u k)).map
              fun p => (p.1, 0)) ∂unitCubeMeas (n + 1) = 0 := fun n => by
      have hz : (∏ _ : Fin (n + 1), (0 : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) rfl
      simp [hz]
    simp only [htail, tsum_zero, add_zero]
    simp only [Finset.sum_const_zero, neg_zero, Real.exp_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, Fin.prod_univ_zero, ENNReal.ofReal_one, one_mul, Finset.univ_unique,
      Finset.sum_singleton, List.ofFn_zero, List.map_nil, lintegral_const, measure_univ, mul_one]
  unfold poissonLIntegral
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  have hm0 : ENNReal.ofReal (Real.exp (-∑ f : E, c * rA f) / ((0 : ℕ).factorial : ℝ)) *
      ∑ π : Fin 0 → E, ENNReal.ofReal (∏ k : Fin 0, c * rA (π k)) *
        ∫⁻ u : Fin 0 → ℝ, F ((List.ofFn fun k => (π k, u k)).map fun p => (p.1, c * p.2))
          ∂unitCubeMeas 0 = ENNReal.ofReal (Real.exp (-c * R_A)) * F [] := by
    rw [hsum_crA, neg_mul]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, Fin.prod_univ_zero, ENNReal.ofReal_one,
      one_mul, Finset.univ_unique, Finset.sum_singleton, List.ofFn_zero, List.map_nil,
      lintegral_const, measure_univ, mul_one]
  rw [hm0]
  congr 1
  rw [tsum_congr fun n => peel_max_term hr A hcpos hFperm hFm n]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hm_n : ∀ n : ℕ, Measurable fun t : ℝ =>
      ENNReal.ofReal (r e * Real.exp (-(c - t) * R_A)) *
        (ENNReal.ofReal (Real.exp (-∑ f, t * rA f) / (n.factorial : ℝ)) *
          ∑ ρ : Fin n → E, ENNReal.ofReal (∏ j, t * rA (ρ j)) *
            ∫⁻ v : Fin n → ℝ,
              F ((e, t) :: (List.ofFn fun j => (ρ j, v j)).map fun p => (p.1, t * p.2))
                ∂unitCubeMeas n) := fun n => by
    refine (Measurable.ennreal_ofReal (measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.sub measurable_id).neg.mul measurable_const)))).mul ?_
    refine (Measurable.ennreal_ofReal ((Real.measurable_exp.comp
      (Finset.measurable_sum _ fun f _ =>
        measurable_id.mul measurable_const).neg).div_const _)).mul ?_
    refine Finset.measurable_sum _ fun ρ _ => ?_
    refine (Measurable.ennreal_ofReal (Finset.measurable_prod _ fun j _ =>
      measurable_id.mul measurable_const)).mul ?_
    have hm_map : Measurable fun p : ℝ × (Fin n → ℝ) =>
        Fin.cons (α := fun _ => ℝ) p.1 (fun j => p.1 * p.2 j) := by
      refine Measurable.of_eval fun k => ?_
      refine Fin.cases ?_ (fun j => ?_) k
      · change Measurable fun p : ℝ × (Fin n → ℝ) => p.1; fun_prop
      · change Measurable fun p : ℝ × (Fin n → ℝ) => p.1 * p.2 j; fun_prop
    have hconv : (fun t : ℝ => ∫⁻ v : Fin n → ℝ,
        F ((e, t) :: (List.ofFn fun j => (ρ j, v j)).map fun p => (p.1, t * p.2))
          ∂unitCubeMeas n) =
        fun t : ℝ => ∫⁻ v : Fin n → ℝ,
          F (List.ofFn fun k : Fin (n + 1) =>
            (Fin.cons (α := fun _ => E) e ρ k,
              Fin.cons (α := fun _ => ℝ) t (fun j => t * v j) k)) ∂unitCubeMeas n := by
      funext t; refine lintegral_congr fun v => ?_
      rw [List.ofFn_succ]; simp [List.map_ofFn, Function.comp_def]
    rw [hconv]
    exact ((hFm (n + 1) (Fin.cons (α := fun _ => E) e ρ)).comp hm_map).lintegral_prod_right'
  rw [← lintegral_tsum fun n => (hm_n n).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  rw [ENNReal.tsum_mul_left]

end ProbabilityTheory
