/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Percolation.Tools.Probability.MarkedPoisson.PeelMax
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The first mark of a label

Reflecting marks and peeling the largest one yields a decomposition at the
smallest mark with a prescribed label.

See `GUIDE.md` §8.1.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Reflecting every atom mark by `u ↦ 1 - u`. -/
def wordReflect (w : List (E × ℝ)) : List (E × ℝ) :=
  w.map fun p => (p.1, 1 - p.2)

omit [Fintype E] [DecidableEq E] in
/-- Reflection preserves permutations of words. -/
theorem wordReflect_perm {w₁ w₂ : List (E × ℝ)} (hp : w₁.Perm w₂) :
    (wordReflect w₁).Perm (wordReflect w₂) :=
  hp.map _

omit [Fintype E] in
/-- Reflecting the marks leaves the occupied labels unchanged. -/
theorem wordOccupied_reflect (w : List (E × ℝ)) :
    wordOccupied (wordReflect w) = wordOccupied w :=
  wordOccupied_map_snd (fun _ x => 1 - x) w

/-- Minimum mark among atoms on edge `e` in `w` (default `1` if `e` has no atom in `w`). -/
noncomputable def wordMinMark (e : E) (w : List (E × ℝ)) : ℝ :=
  (w.filter fun p => decide (p.1 = e)).foldr (fun p acc => min p.2 acc) 1

omit [Fintype E] [DecidableEq E] in
private theorem le_foldr_min {l : List (E × ℝ)} {c init : ℝ} (hi : c ≤ init)
    (hl : ∀ p ∈ l, c ≤ p.2) : c ≤ l.foldr (fun p acc => min p.2 acc) init := by
  induction l with
  | nil => exact hi
  | cons p t ih =>
    simp only [List.foldr_cons]
    exact le_min (hl p List.mem_cons_self) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

omit [Fintype E] [DecidableEq E] in
private theorem foldr_min_le_of_mem {l : List (E × ℝ)} {p : E × ℝ} (hp : p ∈ l) (init : ℝ) :
    l.foldr (fun q acc => min q.2 acc) init ≤ p.2 := by
  induction l with
  | nil => cases hp
  | cons q t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hp with rfl | hpt
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hpt)

omit [Fintype E] in
/-- The minimum mark of a label is independent of the order of the atoms. -/
theorem wordMinMark_perm (e : E) {w₁ w₂ : List (E × ℝ)} (hp : w₁.Perm w₂) :
    wordMinMark e w₁ = wordMinMark e w₂ := by
  unfold wordMinMark
  exact (hp.filter (fun p : E × ℝ => decide (p.1 = e))).foldr_eq'
    (fun x _ y _ z => min_left_comm y.2 x.2 z) 1

omit [Fintype E] in
/-- The minimum with default value one never exceeds one. -/
theorem wordMinMark_le_one (e : E) (w : List (E × ℝ)) : wordMinMark e w ≤ 1 := by
  unfold wordMinMark
  induction (w.filter fun p => decide (p.1 = e)) with
  | nil => exact le_rfl
  | cons p l ih => exact (min_le_right _ _).trans ih

omit [Fintype E] in
/-- Appending a word without the given label preserves its minimum mark. -/
theorem wordMinMark_append_disjoint (e : E) (w₁ w₂ : List (E × ℝ))
    (h₂ : ∀ p ∈ w₂, p.1 ≠ e) :
    wordMinMark e (w₁ ++ w₂) = wordMinMark e w₁ := by
  unfold wordMinMark
  rw [List.filter_append]
  have hnil : w₂.filter (fun p => decide (p.1 = e)) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp [h₂ p hp]
  rw [hnil, List.append_nil]

omit [Fintype E] in
/-- Prepending a smallest mark realizes the minimum. -/
theorem wordMinMark_cons_self_of_le (e : E) {t : ℝ} (ht : t ≤ 1) {w : List (E × ℝ)}
    (hw : ∀ p ∈ w, p.1 = e → t ≤ p.2) :
    wordMinMark e ((e, t) :: w) = t := by
  unfold wordMinMark
  simp only [List.filter_cons, decide_true, ↓reduceIte, List.foldr_cons]
  refine min_eq_left (le_foldr_min ht fun p hp => ?_)
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  exact hw p hp1 (of_decide_eq_true hp2)

omit [Fintype E] in
private theorem wordOccupied_filter_ne {e f : E} (hfe : f ≠ e) (w : List (E × ℝ)) :
    wordOccupied (w.filter fun p => decide (p.1 ≠ e)) f = wordOccupied w f := by
  simp only [wordOccupied]
  refine decide_eq_decide.2 (exists_congr fun p => ?_)
  constructor
  · rintro ⟨hp, rfl⟩; exact ⟨(List.mem_filter.1 hp).1, rfl⟩
  · rintro ⟨hp, rfl⟩; exact ⟨List.mem_filter.2 ⟨hp, decide_eq_true hfe⟩, rfl⟩

omit [Fintype E] in
private theorem wordMinMark_filter_ne {e f : E} (hfe : f ≠ e) (w : List (E × ℝ)) :
    wordMinMark f (w.filter fun p => decide (p.1 ≠ e)) = wordMinMark f w := by
  unfold wordMinMark
  congr 1; rw [List.filter_filter]
  refine List.filter_congr fun p _ => ?_
  by_cases hpf : p.1 = f <;> simp [hpf, hfe]

omit [Fintype E] in
private theorem measurable_foldr_min (e : E) :
    ∀ {m : ℕ} (π : Fin m → E),
      Measurable fun u : Fin m → ℝ =>
        wordMinMark e (List.ofFn fun k => (π k, u k))
  | 0, _ => by simp [wordMinMark]
  | m + 1, π => by
    have hstep : (fun u : Fin (m + 1) → ℝ =>
        wordMinMark e (List.ofFn fun k => (π k, u k))) = fun u =>
        if π 0 = e then min (u 0) (wordMinMark e (List.ofFn fun k : Fin m =>
            (π k.succ, u k.succ)))
        else wordMinMark e (List.ofFn fun k : Fin m => (π k.succ, u k.succ)) := by
      funext u; unfold wordMinMark
      rw [List.ofFn_succ, List.filter_cons]
      by_cases h0 : π 0 = e <;> simp [h0]
    rw [hstep]
    have htail : Measurable fun u : Fin (m + 1) → ℝ =>
        wordMinMark e (List.ofFn fun k : Fin m => (π k.succ, u k.succ)) :=
      (measurable_foldr_min e (fun k => π k.succ)).comp
        (Measurable.of_eval fun k => measurable_pi_apply k.succ)
    by_cases h0 : π 0 = e
    · simp only [h0, ↓reduceIte]; exact (measurable_pi_apply 0).min htail
    · simp only [h0, ↓reduceIte]; exact htail

/-- Reflection `x ↦ 1 - x` preserves the uniform probability measure on `(0, 1)`. -/
theorem measurePreserving_sub_one_Ioo :
    MeasurePreserving (fun x : ℝ => 1 - x)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hpre : (fun x : ℝ => 1 - x) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmp :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 : ℝ)).restrict_preimage_emb
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding (Set.Ioo (0 : ℝ) 1)
  rwa [hpre] at hmp

/-- Reflection `u ↦ (fun k => 1 - u k)` preserves `unitCubeMeas m`. -/
theorem measurePreserving_unitCubeMeas_reflect (m : ℕ) :
    MeasurePreserving (fun u : Fin m → ℝ => fun k => 1 - u k)
      (unitCubeMeas m) (unitCubeMeas m) := by
  unfold unitCubeMeas
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Fin m => volume.restrict (Set.Ioo (0 : ℝ) 1))
    (fun _ : Fin m => volume.restrict (Set.Ioo (0 : ℝ) 1))
    (fun _ => measurePreserving_sub_one_Ioo)

omit [DecidableEq E] in
/-- Reflection invariance of `poissonLIntegral`: replacing every mark `u` by `1 - u` preserves
the marked Poisson integral. -/
theorem poissonLIntegral_reflect (r : E → ℝ) (F : List (E × ℝ) → ℝ≥0∞) :
    poissonLIntegral r (fun w => F (wordReflect w)) = poissonLIntegral r F := by
  unfold poissonLIntegral
  refine tsum_congr fun m => congrArg _ (Finset.sum_congr rfl fun π _ => congrArg _ ?_)
  let eRefl : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.subLeft (1 : ℝ)
  have hmp : MeasurePreserving eRefl (unitCubeMeas m) (unitCubeMeas m) :=
    measurePreserving_unitCubeMeas_reflect m
  have hcomp := hmp.lintegral_comp_emb eRefl.measurableEmbedding
    (fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k)))
  convert hcomp using 1
  refine lintegral_congr fun u => ?_
  simp only [wordReflect, List.map_ofFn, Function.comp_def, eRefl]
  rfl

omit [Fintype E] in
private theorem list_filter_ofFn_eq_ofFn {m : ℕ} (π : Fin m → E) (u : Fin m → ℝ) (e : E) :
    let S : Finset (Fin m) := univ.filter fun k => π k ≠ e
    let eS : Fin S.card ≃ {k : Fin m // k ∈ S} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    ((List.ofFn fun k => (π k, u k)).filter fun p => decide (p.1 ≠ e)).Perm
      (List.ofFn fun i : Fin S.card => (π (eS i).val, u (eS i).val)) := by
  intro S eS
  rw [← Multiset.coe_eq_coe]
  have h1 : (((List.ofFn fun k => (π k, u k)).filter fun p => decide (p.1 ≠ e)) : Multiset _) =
      ((univ : Finset (Fin m)).val.map fun k => (π k, u k)).filter (fun p => decide (p.1 ≠ e)) := by
    rw [List.ofFn_eq_map]; rfl
  have hbij : ((List.ofFn fun i : Fin S.card => (eS i).val) : Multiset (Fin m)) = S.val := by
    have hmap : (univ : Finset (Fin S.card)).map eS.toEmbedding =
        (univ : Finset {k : Fin m // k ∈ S}) := Finset.map_univ_equiv eS
    have hval : (univ : Finset {k : Fin m // k ∈ S}).val.map Subtype.val = S.val := by
      have := congrArg Finset.val (Finset.attach_map_val (s := S))
      simpa [Finset.attach_val] using this
    rw [List.ofFn_eq_map]
    change (univ : Finset (Fin S.card)).val.map (Subtype.val ∘ eS) = S.val
    rw [← Multiset.map_map, ← hval]
    congr 1
    exact congrArg Finset.val hmap
  have h2 : ((List.ofFn fun i : Fin S.card => (π (eS i).val, u (eS i).val)) : Multiset _) =
      (S.val.map fun k => (π k, u k)) := by
    rw [← hbij, List.ofFn_eq_map, List.ofFn_eq_map]
    change (univ : Finset (Fin S.card)).val.map (fun i => (π (eS i).val, u (eS i).val)) =
      ((univ : Finset (Fin S.card)).val.map fun i => (eS i).val).map fun k => (π k, u k)
    rw [Multiset.map_map]; rfl
  rw [h1, h2, Multiset.filter_map]
  simp [S]

omit [Fintype E] in
private theorem measurable_filter_comp {α : Type*} [MeasurableSpace α] {F : List (E × ℝ) → α}
    (hFp : ∀ w₁ w₂, w₁.Perm w₂ → F w₁ = F w₂)
    (hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k)))
    (e : E) (m : ℕ) (π : Fin m → E) :
    Measurable fun u : Fin m → ℝ =>
      F ((List.ofFn fun k => (π k, u k)).filter fun p => decide (p.1 ≠ e)) := by
  let S : Finset (Fin m) := univ.filter fun k => π k ≠ e
  let eS : Fin S.card ≃ {k : Fin m // k ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have heq : (fun u : Fin m → ℝ =>
      F ((List.ofFn fun k => (π k, u k)).filter fun p => decide (p.1 ≠ e))) =
      fun u => F (List.ofFn fun i : Fin S.card => (π (eS i).val, u (eS i).val)) := by
    funext u; exact hFp _ _ (list_filter_ofFn_eq_ofFn π u e)
  rw [heq]
  exact (hFm S.card (fun i => π (eS i).val)).comp
    (Measurable.of_eval fun i => measurable_pi_apply (eS i).val)

omit [Fintype E] in
private theorem measurable_filter_pair {Φ : ℝ → List (E × ℝ) → ℝ≥0∞}
    (hΦp : ∀ x w₁ w₂, w₁.Perm w₂ → Φ x w₁ = Φ x w₂)
    (hΦm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun p : ℝ × (Fin m → ℝ) => Φ p.1 (List.ofFn fun k => (π k, p.2 k)))
    (e : E) (m : ℕ) (π : Fin m → E) :
    Measurable fun u : Fin m → ℝ =>
      Φ (wordMinMark e (List.ofFn fun k => (π k, u k)))
        ((List.ofFn fun k => (π k, u k)).filter fun p => decide (p.1 ≠ e)) := by
  let S : Finset (Fin m) := univ.filter fun k => π k ≠ e
  let eS : Fin S.card ≃ {k : Fin m // k ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have heq : (fun u : Fin m → ℝ =>
      Φ (wordMinMark e (List.ofFn fun k => (π k, u k)))
        ((List.ofFn fun k => (π k, u k)).filter fun p => decide (p.1 ≠ e))) =
      fun u => Φ (wordMinMark e (List.ofFn fun k => (π k, u k)))
        (List.ofFn fun i : Fin S.card => (π (eS i).val, u (eS i).val)) := by
    funext u; exact hΦp _ _ _ (list_filter_ofFn_eq_ofFn π u e)
  rw [heq]
  exact (hΦm S.card (fun i => π (eS i).val)).comp
    ((measurable_foldr_min e π).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply (eS i).val))

/-- **One-edge minimum-mark Poisson splitting**: decomposes `poissonLIntegral r` by isolating
whether edge `e` is occupied and its minimum arrival mark `x ∈ (0, 1)` (density
`r e * exp (-r e * x)`), leaving an independent Poisson process on `Function.update r e 0`. -/
theorem poissonLIntegral_split_edge_min {r : E → ℝ} (hr : ∀ f, 0 ≤ r f) (e : E)
    {Φ0 : List (E × ℝ) → ℝ≥0∞} {Φ1 : ℝ → List (E × ℝ) → ℝ≥0∞}
    (h0p : ∀ w₁ w₂, w₁.Perm w₂ → Φ0 w₁ = Φ0 w₂)
    (h1p : ∀ x w₁ w₂, w₁.Perm w₂ → Φ1 x w₁ = Φ1 x w₂)
    (h0m : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => Φ0 (List.ofFn fun k => (π k, u k)))
    (h1m : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun p : ℝ × (Fin m → ℝ) => Φ1 p.1 (List.ofFn fun k => (π k, p.2 k))) :
    poissonLIntegral r (fun w =>
        if wordOccupied w e then Φ1 (wordMinMark e w) (w.filter fun p => decide (p.1 ≠ e))
        else Φ0 (w.filter fun p => decide (p.1 ≠ e))) =
      ENNReal.ofReal (Real.exp (-r e)) * poissonLIntegral (Function.update r e 0) Φ0 +
        ∫⁻ x in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r e * Real.exp (-r e * x)) *
            poissonLIntegral (Function.update r e 0) (Φ1 x) := by
  let r₁ : E → ℝ := fun f => if f ∈ ({e} : Finset E) then r f else 0
  let r₂ : E → ℝ := Function.update r e 0
  have hr₁ : ∀ f, 0 ≤ r₁ f := fun f => by dsimp only [r₁]; split_ifs <;> [exact hr f; exact le_rfl]
  have hr₂ : ∀ f, 0 ≤ r₂ f := fun f => by by_cases hf : f = e <;> simp [r₂, hf, hr f]
  have hr_eq : r = fun f => r₁ f + r₂ f := by
    funext f; by_cases hf : f = e <;> simp [r₁, r₂, hf]
  let F : List (E × ℝ) → ℝ≥0∞ := fun w =>
    if wordOccupied w e then Φ1 (wordMinMark e w) (w.filter fun p => decide (p.1 ≠ e))
    else Φ0 (w.filter fun p => decide (p.1 ≠ e))
  have hFp : ∀ w₁ w₂, w₁.Perm w₂ → F w₁ = F w₂ := fun w₁ w₂ hp => by
    dsimp only [F]
    rw [wordOccupied_perm hp, wordMinMark_perm e hp, h0p _ _ (hp.filter _), h1p _ _ _ (hp.filter _)]
  have hFm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => F (List.ofFn fun k => (π k, u k)) := fun m π => by
    dsimp only [F]; simp_rw [wordOccupied_ofFn]
    by_cases ho : occupied π e = true
    · simp only [ho, ↓reduceIte]; exact measurable_filter_pair h1p h1m e m π
    · simp only [ho, Bool.false_eq_true, ↓reduceIte]; exact measurable_filter_comp h0p h0m e m π
  let G : List (E × ℝ) → ℝ≥0∞ := fun w₁ =>
    if wordOccupied w₁ e then poissonLIntegral r₂ (Φ1 (wordMinMark e w₁))
    else poissonLIntegral r₂ Φ0
  have hsup : poissonLIntegral r F = poissonLIntegral r₁ G := by
    rw [hr_eq, poissonLIntegral_superpose hr₁ hr₂ hFp hFm]
    refine poissonLIntegral_congr_ae_pos r₁ fun m₁ π₁ hπ₁ =>
      Filter.Eventually.of_forall fun u₁ => ?_
    have hall1 : ∀ k : Fin m₁, π₁ k = e := fun k => by
      by_contra hne; exact hπ₁ k (by simp [r₁, hne])
    let w₁ : List (E × ℝ) := List.ofFn fun k => (π₁ k, u₁ k)
    change poissonLIntegral r₂ (fun w₂ => F (w₁ ++ w₂)) = G w₁
    dsimp only [G]
    by_cases ho1 : wordOccupied w₁ e = true
    · simp only [ho1, ↓reduceIte]
      refine poissonLIntegral_congr_ae_pos r₂ fun m₂ π₂ hπ₂ =>
        Filter.Eventually.of_forall fun u₂ => ?_
      have hall2 : ∀ k : Fin m₂, π₂ k ≠ e := fun k h => hπ₂ k (by simp [r₂, h])
      let w₂ : List (E × ℝ) := List.ofFn fun k => (π₂ k, u₂ k)
      have hdisj2 : ∀ p ∈ w₂, p.1 ≠ e := fun p hp => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp; exact hall2 k
      have hfilt : (w₁ ++ w₂).filter (fun p => decide (p.1 ≠ e)) = w₂ := by
        rw [List.filter_append]
        have hf1 : w₁.filter (fun p => decide (p.1 ≠ e)) = [] := by
          rw [List.filter_eq_nil_iff]; intro p hp
          obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp; simp [hall1 k]
        have hf2 : w₂.filter (fun p => decide (p.1 ≠ e)) = w₂ := by
          rw [List.filter_eq_self]; intro p hp; simp [hdisj2 p hp]
        rw [hf1, hf2, List.nil_append]
      change F (w₁ ++ w₂) = Φ1 (wordMinMark e w₁) w₂
      simp only [F, wordOccupied_append, ho1, Bool.true_or, ↓reduceIte,
        wordMinMark_append_disjoint e w₁ w₂ hdisj2, hfilt]
    · simp only [ho1, Bool.false_eq_true, ↓reduceIte]
      refine poissonLIntegral_congr_ae_pos r₂ fun m₂ π₂ hπ₂ =>
        Filter.Eventually.of_forall fun u₂ => ?_
      have hall2 : ∀ k : Fin m₂, π₂ k ≠ e := fun k h => hπ₂ k (by simp [r₂, h])
      let w₂ : List (E × ℝ) := List.ofFn fun k => (π₂ k, u₂ k)
      have hdisj2 : ∀ p ∈ w₂, p.1 ≠ e := fun p hp => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp; exact hall2 k
      have hocc2 : wordOccupied w₂ e = false := by
        simp only [wordOccupied, decide_eq_false_iff_not]
        rintro ⟨p, hp, hpe⟩; exact hdisj2 p hp hpe
      have hfilt : (w₁ ++ w₂).filter (fun p => decide (p.1 ≠ e)) = w₂ := by
        rw [List.filter_append]
        have hf1 : w₁.filter (fun p => decide (p.1 ≠ e)) = [] := by
          rw [List.filter_eq_nil_iff]; intro p hp
          obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp; simp [hall1 k]
        have hf2 : w₂.filter (fun p => decide (p.1 ≠ e)) = w₂ := by
          rw [List.filter_eq_self]; intro p hp; simp [hdisj2 p hp]
        rw [hf1, hf2, List.nil_append]
      change F (w₁ ++ w₂) = Φ0 w₂
      simp only [F, wordOccupied_append, hocc2, Bool.or_false, ho1, Bool.false_eq_true, ↓reduceIte,
        hfilt]
  have hG_meas : Measurable fun x : ℝ => poissonLIntegral r₂ (Φ1 x) := by
    unfold poissonLIntegral
    refine Measurable.tsum fun m => measurable_const.mul (Finset.measurable_sum _ fun π _ =>
      measurable_const.mul (Measurable.lintegral_prod_right' (h1m m π)))
  have hGRp : ∀ w₁ w₂, w₁.Perm w₂ → G (wordReflect w₁) = G (wordReflect w₂) := fun w₁ w₂ hp => by
    dsimp only [G]
    rw [wordOccupied_perm (wordReflect_perm hp), wordMinMark_perm e (wordReflect_perm hp)]
  have hGRm : ∀ (m : ℕ) (π : Fin m → E),
      Measurable fun u : Fin m → ℝ => G (wordReflect (List.ofFn fun k => (π k, u k)))
        := fun m π => by
    dsimp only [G]; simp_rw [wordOccupied_reflect, wordOccupied_ofFn]
    by_cases ho : occupied π e = true
    · simp only [ho, ↓reduceIte]
      have heq : (fun u : Fin m → ℝ =>
          poissonLIntegral r₂ (Φ1 (wordMinMark e (wordReflect (List.ofFn fun k => (π k, u k)))))) =
          fun u => poissonLIntegral r₂
            (Φ1 (wordMinMark e (List.ofFn fun k => (π k, 1 - u k)))) := by
        funext u; simp [wordReflect, List.map_ofFn, Function.comp_def]
      rw [heq]
      exact hG_meas.comp ((measurable_foldr_min e π).comp
        (Measurable.of_eval fun k => measurable_const.sub (measurable_pi_apply k)))
    · simp only [ho, Bool.false_eq_true, ↓reduceIte]; exact measurable_const
  rw [hsup, ← poissonLIntegral_reflect r₁ G]
  have hpeel := poissonLIntegral_peel_max hr ({e} : Finset E) zero_le_one hGRp hGRm
  have hcr : (fun f => (1 : ℝ) * (if f ∈ ({e} : Finset E) then r f else 0)) = r₁ := by
    funext f; simp [r₁]
  have hmap1 : ∀ w : List (E × ℝ), w.map (fun p => (p.1, p.2)) = w := fun w => by
    induction w with | nil => rfl | cons p t ih => simp [ih]
  simp only [one_mul, hmap1, Finset.sum_singleton, neg_mul] at hpeel
  rw [hpeel]
  have hGnil : G (wordReflect []) = poissonLIntegral r₂ Φ0 := by
    simp [G, wordReflect, wordOccupied]
  rw [hGnil]; congr 1
  have hinner : ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (r e * Real.exp (-((1 - t) * r e))) *
        poissonLIntegral (fun f => t * r₁ f)
          (fun w => G (wordReflect ((e, t) :: w.map fun p => (p.1, t * p.2)))) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r e * Real.exp (-((1 - t) * r e))) * poissonLIntegral r₂ (Φ1 (1 - t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    congr 1
    have htr₁ : ∀ f, 0 ≤ t * r₁ f := fun f => mul_nonneg ht.1.le (hr₁ f)
    rw [← poissonLIntegral_const htr₁ (poissonLIntegral r₂ (Φ1 (1 - t)))]
    refine poissonLIntegral_congr_ae (fun f => t * r₁ f) fun m π => ?_
    filter_upwards [ae_unitCubeMeas_mem_Ioo m] with u hu
    have hocc : wordOccupied (wordReflect ((e, t) ::
        (List.ofFn fun k => (π k, u k)).map fun p => (p.1, t * p.2))) e = true := by
      simp [wordOccupied, wordReflect]
    have hmin : wordMinMark e (wordReflect ((e, t) ::
        (List.ofFn fun k => (π k, u k)).map fun p => (p.1, t * p.2))) = 1 - t := by
      simp only [wordReflect, List.map_cons]
      refine wordMinMark_cons_self_of_le e (by linarith [ht.1]) ?_
      intro p hp _
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hq'
      have hle : t * u k ≤ t := mul_le_of_le_one_right ht.1.le (hu k).2.le
      linarith
    simp only [G, hocc, ↓reduceIte, hmin]
  rw [hinner]
  have hm_x : Measurable fun x : ℝ =>
      ENNReal.ofReal (r e * Real.exp (-r e * x)) * poissonLIntegral r₂ (Φ1 x) :=
    (Measurable.ennreal_ofReal (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_id)))).mul hG_meas
  rw [← measurePreserving_sub_one_Ioo.lintegral_comp hm_x]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  congr 2; ring_nf

/-- Exact exponential integral over `(0, 1)` in `ℝ≥0∞`:
`∫⁻ x in (0, 1), r_e * exp (-a * r_e * x) = (1 - exp (-a * r_e)) / a` for `a > 0`, `r_e ≥ 0`. -/
theorem setLIntegral_exp_Ioo {a re : ℝ} (ha : 0 < a) (hre : 0 ≤ re) :
    ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (re * Real.exp (-a * re * x)) =
      ENNReal.ofReal ((1 - Real.exp (-a * re)) / a) := by
  rcases hre.eq_or_lt with rfl | hpos
  · simp
  have hf_nn : ∀ x : ℝ, 0 ≤ re * Real.exp (-a * re * x) := fun x =>
    mul_nonneg hpos.le (Real.exp_pos _).le
  have hcont : Continuous fun x : ℝ => re * Real.exp (-a * re * x) := by fun_prop
  have hint_real : ∫ x in Set.Ioo (0 : ℝ) 1, re * Real.exp (-a * re * x) =
      (1 - Real.exp (-a * re)) / a := by
    rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    let F : ℝ → ℝ := fun x => -Real.exp (-a * re * x) / a
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (re * Real.exp (-a * re * x)) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => -a * re * t) (-a * re) x := by
        simpa using (hasDerivAt_id x).const_mul (-a * re)
      have h2 := h1.exp.neg.div_const a
      convert h2 using 1
      field_simp [ha.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp [F]; ring
  have hbridge := MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (Filter.Eventually.of_forall hf_nn) hcont.aestronglyMeasurable
  have hfin : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (re * Real.exp (-a * re * x)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := re)) ?_
    calc ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (re * Real.exp (-a * re * x))
        ≤ ∫⁻ _ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal re := by
          refine setLIntegral_mono' measurableSet_Ioo fun x hx => ENNReal.ofReal_le_ofReal ?_
          have hle : Real.exp (-a * re * x) ≤ 1 :=
            Real.exp_le_one_iff.2 (by
              have : 0 ≤ a * re * x := mul_nonneg (mul_nonneg ha.le hpos.le) hx.1.le; linarith)
          nlinarith
      _ = ENNReal.ofReal re := by simp
  rw [← ENNReal.ofReal_toReal hfin, ← hbridge, hint_real]

end ProbabilityTheory
