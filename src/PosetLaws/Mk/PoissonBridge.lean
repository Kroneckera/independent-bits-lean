/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.PoissonOccupancy
public import PosetLaws.Laws.Reading
public import PosetLaws.Mk.Words
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Poisson bridge: from word counts to laws

Outline: GUIDE.md §3.13.

Statement in words: a signed combination `L` of words of one length `k` over a poset `P`
whose full-support word counts are nonnegative for every monotone map on every finite set
takes a nonnegative value on every finite independent-Bernoulli image law, where a word is
valued by the product of the law's masses of its letters
(`wordSum_nonneg_of_mem_finiteImageLaws`).

Route (single Poisson pool): the cells are pairs (slot `j`, input `e`) with rate
`μ (j, e) = -log (1 - pₑ)`.  By `BernoulliCube.hasSum_poissonOccupancy` the occupied cells are
independent, cell `(j, e)` occupied with probability `pₑ`, so slot `j` reads an independent
sample of the Bernoulli product.  For `n` balls with input labels `ℓ` and slots `σ`, the sum
over `σ` of the word indicator is the word count of the clone map `cloneMap f ℓ` on `Fin n`
(`wordCount_univ_eq_sum`), which the hypothesis makes nonnegative. Biases equal to `1` are not
needed, since every image law comes from biases in `(0, 1)` (`exists_fullSupport_reading`).
-/

@[expose] public section

namespace PosetLaws.Mk

open Finset BernoulliCube PosetLaws.Laws

section WordCountFun

variable {C P : Type*} [DecidableEq C] [DecidableEq P] [Fintype C]

omit [DecidableEq P] in
/-- A value of `Option (Fin 0)` is `none`. -/
theorem wordCount_option_fin_zero_eq_none (x : Option (Fin ([] : List P).length)) : x = none := by
  cases x with
  | none => rfl
  | some j => exact j.elim0

/-- The empty word: only the placement sending everything nowhere, admissible iff `U = ∅`. -/
theorem card_placement_nil (F : Finset C → P) (U : Finset C) :
    (univ.filter fun σ : C → Option (Fin ([] : List P).length) =>
      (∀ c, σ c = none ↔ c ∉ U) ∧
        ∀ j : Fin ([] : List P).length,
          F (univ.filter fun c => σ c = some j) = ([] : List P)[(j : ℕ)]).card =
      if U = ∅ then 1 else 0 := by
  by_cases hU : U = ∅
  · rw [ite_eq_left hU, Finset.card_eq_one]
    refine ⟨fun _ => none, ?_⟩
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro -
      funext c
      exact wordCount_option_fin_zero_eq_none _
    · rintro rfl
      refine ⟨fun c => ?_, fun j => j.elim0⟩
      simp [hU]
  · rw [ite_eq_right hU, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    obtain ⟨c, hc⟩ : U.Nonempty := Finset.ne_empty_iff_nonempty.mp hU
    exact (hσ.2.1 c).mp (wordCount_option_fin_zero_eq_none _) hc

/-- Slot `0` is dropped: the predecessor map on slots (`none` and slot `0` go to `none`). -/
theorem placement_pred_none {n : ℕ} (s : Option (Fin (n + 1))) :
    (s.bind fun j => if h : j.val = 0 then none else some ⟨j.val - 1, by have := j.isLt; omega⟩ :
      Option (Fin n)) = none ↔ s = none ∨ s = some 0 := by
  rcases s with _ | ⟨_ | j, hj⟩ <;> simp

theorem placement_pred_some {n : ℕ} (s : Option (Fin (n + 1))) (k : Fin n) :
    (s.bind fun j => if h : j.val = 0 then none else some ⟨j.val - 1, by have := j.isLt; omega⟩ :
      Option (Fin n)) = some k ↔ s = some k.succ := by
  rcases s with _ | ⟨_ | j, hj⟩
  · simp
  · simp [(Fin.succ_ne_zero k).symm]
  · simp only [Fin.val_eq_zero_iff, Option.bind_some, Fin.mk_eq_zero, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceDIte, add_tsub_cancel_right, Option.some.injEq]
    constructor
    · intro h
      subst h
      rfl
    · intro h
      exact Fin.ext (by simpa using congrArg Fin.val h)

/-- Peeling the first slot of a labelled placement. -/
theorem card_placement_cons (F : Finset C → P) (a : P) (w : List P) (U : Finset C) :
    (univ.filter fun σ : C → Option (Fin (a :: w).length) =>
      (∀ c, σ c = none ↔ c ∉ U) ∧
        ∀ j : Fin (a :: w).length, F (univ.filter fun c => σ c = some j) = (a :: w)[(j : ℕ)]).card =
      ∑ X ∈ U.powerset.filter (fun X => F X = a),
        (univ.filter fun σ : C → Option (Fin w.length) =>
          (∀ c, σ c = none ↔ c ∉ U \ X) ∧
            ∀ j : Fin w.length, F (univ.filter fun c => σ c = some j) = w[(j : ℕ)]).card := by
  classical
  change (univ.filter fun σ : C → Option (Fin (w.length + 1)) =>
      (∀ c, σ c = none ↔ c ∉ U) ∧
        ∀ j : Fin (w.length + 1), F (univ.filter fun c => σ c = some j) = (a :: w)[(j : ℕ)]).card =
      ∑ X ∈ U.powerset.filter (fun X => F X = a),
        (univ.filter fun σ : C → Option (Fin w.length) =>
          (∀ c, σ c = none ↔ c ∉ U \ X) ∧
            ∀ j : Fin w.length, F (univ.filter fun c => σ c = some j) = w[(j : ℕ)]).card
  rw [← Finset.card_sigma]
  refine Finset.card_nbij'
    (fun σ : C → Option (Fin (w.length + 1)) => (⟨univ.filter fun c => σ c = some 0,
      fun c => (σ c).bind fun j => if h : j.val = 0 then none else
        some ⟨j.val - 1, by have := j.isLt; omega⟩⟩ :
        Σ _ : Finset C, C → Option (Fin w.length)))
    (fun p : (Σ _ : Finset C, C → Option (Fin w.length)) => fun c =>
      if c ∈ p.1 then some 0 else (p.2 c).map Fin.succ) ?_ ?_ ?_ ?_
  · -- forward maps into the sigma set
    rintro σ hσ
    rw [Finset.mem_coe, Finset.mem_filter] at hσ
    obtain ⟨-, hU, hF⟩ := hσ
    rw [Finset.mem_coe, Finset.mem_sigma]
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun c hc => ?_, ?_⟩
      · rw [Finset.mem_filter] at hc
        by_contra hcU
        have h2 := (hU c).mpr hcU
        rw [hc.2] at h2
        cases h2
      · simpa using hF 0
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun c => ?_, fun j => ?_⟩
      · rw [placement_pred_none]
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
          not_not, ← hU c]
      · simp only [placement_pred_some]
        simpa using hF j.succ
  · -- backward maps into the LHS set
    rintro ⟨X, τ⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_univ, true_and] at hp
    obtain ⟨⟨hXU, hXF⟩, hτc, hτF⟩ := hp
    have key : ∀ c, c ∉ X → (τ c = none ↔ c ∉ U) := by
      intro c hcX
      rw [hτc c]
      simp [hcX]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun c => ?_, fun j => ?_⟩
    · by_cases hc : c ∈ X
      · simp [hc, hXU hc]
      · simp [hc, key c hc]
    · induction j using Fin.cases with
      | zero =>
        have hset : univ.filter (fun c => (if c ∈ X then (some 0 : Option (Fin (w.length + 1)))
            else (τ c).map Fin.succ) = some 0) = X := by
          ext c
          by_cases hc : c ∈ X
          · simp [hc]
          · cases hτ' : τ c <;> simp [hc]
        simp only [hset]
        simpa using hXF
      | succ k =>
        have hiff : ∀ c, (if c ∈ X then (some 0 : Option (Fin (w.length + 1)))
            else (τ c).map Fin.succ) = some k.succ ↔ τ c = some k := by
          intro c
          by_cases hc : c ∈ X
          · have h1 : τ c = none := (hτc c).mpr (fun h => (Finset.mem_sdiff.mp h).2 hc)
            simp [hc, h1, (Fin.succ_ne_zero k).symm]
          · cases hτ' : τ c <;> simp [hc]
        simp only [hiff]
        simpa using hτF k
  · -- left inverse
    rintro σ hσ
    rw [Finset.mem_coe, Finset.mem_filter] at hσ
    dsimp only
    funext c
    split_ifs with hc
    · exact (Finset.mem_filter.mp hc).2.symm
    · rcases hs : σ c with _ | ⟨_ | k, hk⟩
      · rfl
      · exfalso
        apply hc
        simp [hs]
      · rfl
  · -- right inverse
    rintro ⟨X, τ⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_univ, true_and] at hp
    obtain ⟨⟨hXU, hXF⟩, hτc, hτF⟩ := hp
    have hX : univ.filter (fun c => (if c ∈ X then (some 0 : Option (Fin (w.length + 1)))
        else (τ c).map Fin.succ) = some 0) = X := by
      ext c
      by_cases hc : c ∈ X
      · simp [hc]
      · cases hτ' : τ c <;> simp [hc]
    have hτ : (fun c => (if c ∈ X then (some 0 : Option (Fin (w.length + 1)))
        else (τ c).map Fin.succ).bind fun j => if h : j.val = 0 then none else
          some ⟨j.val - 1, by have := j.isLt; omega⟩) = τ := by
      funext c
      by_cases hc : c ∈ X
      · have h1 : τ c = none := (hτc c).mpr (fun h => (Finset.mem_sdiff.mp h).2 hc)
        rw [ite_eq_left hc, h1]
        rfl
      · rw [ite_eq_right hc]
        cases hτ' : τ c <;> simp
    change (⟨_, _⟩ : Σ _ : Finset C, C → Option (Fin w.length)) = ⟨X, τ⟩
    exact Sigma.ext hX (heq_of_eq hτ)

/-- `wordCount F w U` counts the placements of `U` into the slots of `w` with its labels. -/
theorem wordCount_eq_card_placement (F : Finset C → P) (w : List P) (U : Finset C) :
    wordCount F w U = (univ.filter fun σ : C → Option (Fin w.length) =>
      (∀ c, σ c = none ↔ c ∉ U) ∧
        ∀ j : Fin w.length, F (univ.filter fun c => σ c = some j) = w[(j : ℕ)]).card := by
  induction w generalizing U with
  | nil => rw [wordCount_nil, card_placement_nil]
  | cons a w ih =>
    rw [wordCount_cons, card_placement_cons]
    exact Finset.sum_congr rfl fun X _ => ih (U \ X)

/-- A value different from `none` is some `some j`. -/
theorem wordCount_exists_some_of_ne_none {n : ℕ} (x : Option (Fin n)) (h : x ≠ none) :
    ∃ j, x = some j := by
  cases x with
  | none => exact absurd rfl h
  | some j => exact ⟨j, rfl⟩

/-- On the full support: functions to the slots. -/
theorem wordCount_univ_eq_sum (F : Finset C → P) (w : List P) :
    (wordCount F w univ : ℝ) = ∑ σ : C → Fin w.length,
      ∏ j : Fin w.length, (if F (univ.filter fun c => σ c = j) = w[(j : ℕ)] then 1 else 0) := by
  have hcard : (univ.filter fun σ : C → Option (Fin w.length) =>
      (∀ c, σ c = none ↔ c ∉ univ) ∧
        ∀ j : Fin w.length, F (univ.filter fun c => σ c = some j) = w[(j : ℕ)]).card =
      (univ.filter fun τ : C → Fin w.length =>
        ∀ j : Fin w.length, F (univ.filter fun c => τ c = j) = w[(j : ℕ)]).card := by
    symm
    refine Finset.card_bij (fun (τ : C → Fin w.length) _ => fun c => some (τ c)) ?_ ?_ ?_
    · intro τ hτ
      obtain ⟨-, hτ⟩ := Finset.mem_filter.mp hτ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun c => by simp, fun j => ?_⟩
      have hfib : (univ.filter fun c => (fun c => some (τ c)) c = some j) =
          univ.filter fun c => τ c = j := by
        ext c
        simp
      rw [hfib]
      exact hτ j
    · intro τ₁ _ τ₂ _ h
      funext c
      exact Option.some_injective _ (congrFun h c)
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      obtain ⟨-, h1, h2⟩ := hσ
      have hne : ∀ c, σ c ≠ none := fun c h => (h1 c).mp h (Finset.mem_univ c)
      choose τ hτ using fun c => wordCount_exists_some_of_ne_none (σ c) (hne c)
      refine ⟨τ, ?_, funext fun c => (hτ c).symm⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      have hfib : (univ.filter fun c => σ c = some j) = univ.filter fun c => τ c = j := by
        ext c
        simp [hτ c]
      rw [← hfib]
      exact h2 j
  have hsum : (∑ x : C → Fin w.length,
      if (∀ j : Fin w.length, F (univ.filter fun c => x c = j) = w[(j : ℕ)]) then (1 : ℝ) else 0) =
      ((univ.filter fun τ : C → Fin w.length =>
        ∀ j : Fin w.length, F (univ.filter fun c => τ c = j) = w[(j : ℕ)]).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [wordCount_eq_card_placement, hcard]
  simp only [Fintype.prod_boole]
  rw [← hsum]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl

end WordCountFun

section Clones

variable {P : Type*} [DecidableEq P]

/-- The clone map: `n` balls labelled by inputs `ℓ`; a set of balls goes to `f` of the set of
inputs it meets. -/
def cloneMap {m n : ℕ} (f : (Fin m → Bool) → P) (ℓ : Fin n → Fin m) (Y : Finset (Fin n)) : P :=
  f fun e => decide (∃ i ∈ Y, ℓ i = e)

omit [DecidableEq P] in
theorem cloneMap_apply {m n : ℕ} (f : (Fin m → Bool) → P) (ℓ : Fin n → Fin m)
    (Y : Finset (Fin n)) : cloneMap f ℓ Y = f fun e => decide (∃ i ∈ Y, ℓ i = e) := rfl

omit [DecidableEq P] in
theorem cloneMap_monotone [PartialOrder P] {m n : ℕ} {f : (Fin m → Bool) → P} (hf : Monotone f)
    (ℓ : Fin n → Fin m) : Monotone (cloneMap f ℓ) := by
  intro Y Y' h
  change f _ ≤ f _
  refine hf fun e => ?_
  simp only [Bool.le_iff_imp, decide_eq_true_eq]
  rintro ⟨i, hi, rfl⟩
  exact ⟨i, h hi, rfl⟩

/-- The product of the masses of a law along a word is a mean over one block of bits for every
letter. -/
theorem prod_map_readingLaw {m : ℕ} (p : Fin m → ℝ) (f : (Fin m → Bool) → P) (w : List P) :
    (w.map (readingLaw p f)).prod = bernExp (fun a : Fin w.length × Fin m => p a.2)
      fun X => ∏ j : Fin w.length, if f (fun e => X (j, e)) = w[(j : ℕ)] then 1 else 0 := by
  rw [← Fin.prod_univ_fun_getElem w (readingLaw p f)]
  simp only [readingLaw, bernExp]
  rw [Fintype.prod_sum]
  refine (Fintype.sum_equiv (Equiv.curry (Fin w.length) (Fin m) Bool) _ _ fun X => ?_).symm
  rw [Finset.prod_mul_distrib, bernWeight, Fintype.prod_prod_type]
  rfl

omit [DecidableEq P] in
/-- The clone map of the labelled balls, with the cell occupation read off the pool. -/
theorem cloneMap_filter_eq_occupied {m n k : ℕ} (f : (Fin m → Bool) → P) (σ : Fin n → Fin k)
    (ℓ : Fin n → Fin m) (j : Fin k) :
    cloneMap f ℓ (univ.filter fun c => σ c = j) =
      f (fun e => BernoulliCube.occupied (fun i => (σ i, ℓ i)) (j, e)) := by
  rw [cloneMap_apply]
  congr 1
  funext e
  simp [BernoulliCube.occupied_apply, Prod.ext_iff]

/-- The Poisson-side sum for `n` balls is a combination of word counts of clone maps. -/
theorem sum_occupied_eq_wordCount {m n : ℕ} (f : (Fin m → Bool) → P) (lam : Fin m → ℝ)
    (w : List P) :
    ∑ π : Fin n → Fin w.length × Fin m, (∏ i, lam (π i).2) *
        ∏ j : Fin w.length,
          (if f (fun e => BernoulliCube.occupied π (j, e)) = w[(j : ℕ)] then 1 else 0) =
      ∑ ℓ : Fin n → Fin m, (∏ i, lam (ℓ i)) * (wordCount (cloneMap f ℓ) w univ : ℝ) := by
  simp only [wordCount_univ_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin w.length) (fun _ => Fin m)) _ _
    fun π => ?_
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ => ?_)
  have key : cloneMap f (fun c => (π c).2) (univ.filter fun c => (π c).1 = j) =
      f (fun e => BernoulliCube.occupied π (j, e)) := by
    rw [cloneMap_filter_eq_occupied]
  change (if f (fun e => BernoulliCube.occupied π (j, e)) = w[(j : ℕ)] then (1 : ℝ) else 0) =
    if cloneMap f (fun c => (π c).2) (univ.filter fun c => (π c).1 = j) = w[(j : ℕ)] then 1 else 0
  rw [key]

/-- One word, biases below `1`: the product of the law's masses is the Poisson average of the
clone-map word counts. -/
theorem hasSum_wordCount_cloneMap {m : ℕ} {p : Fin m → ℝ} (hp : ∀ e, p e < 1)
    (f : (Fin m → Bool) → P) (w : List P) :
    HasSum (fun n : ℕ => Real.exp (-(w.length * ∑ e, -Real.log (1 - p e))) /
        n.factorial * ∑ ℓ : Fin n → Fin m,
          (∏ i, -Real.log (1 - p (ℓ i))) * (wordCount (cloneMap f ℓ) w univ : ℝ))
      ((w.map (readingLaw p f)).prod) := by
  set lam : Fin m → ℝ := fun e => -Real.log (1 - p e) with hlam_def
  have h := BernoulliCube.hasSum_poissonOccupancy (E := Fin w.length × Fin m) (fun a => lam a.2)
    (fun X => ∏ j : Fin w.length, if f (fun e => X (j, e)) = w[(j : ℕ)] then 1 else 0)
  beta_reduce at h
  have hΛ : ∑ a : Fin w.length × Fin m, lam a.2 = w.length * ∑ e, lam e := by
    rw [Fintype.sum_prod_type]
    simp
  have hbias : rateBias (fun a : Fin w.length × Fin m => lam a.2) = fun a => p a.2 :=
    funext fun a => by
      rw [rateBias_apply, hlam_def, neg_neg, Real.exp_log (by linarith [hp a.2]), sub_sub_cancel]
  rw [hΛ, hbias] at h
  rw [prod_map_readingLaw]
  convert h using 1
  funext n
  rw [sum_occupied_eq_wordCount]

end Clones

section Sums

theorem hasSum_list_sum {ι : Type*} (L : List ι) (g : ι → ℕ → ℝ) (a : ι → ℝ)
    (h : ∀ x ∈ L, HasSum (g x) (a x)) :
    HasSum (fun n => (L.map fun x => g x n).sum) (L.map a).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact hasSum_zero
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x List.mem_cons_self).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem list_sum_map_finset_sum {ι κ : Type*} (L : List ι) (s : Finset κ) (g : κ → ι → ℝ) :
    (L.map fun x => ∑ i ∈ s, g i x).sum = ∑ i ∈ s, (L.map fun x => g i x).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

end Sums

/-- **Word counts bound words.** If a signed sum of words of length `k` has a nonnegative word count
for every increasing map of the subsets of a finite set, then it is nonnegative for every law of an
increasing map of independent bits. -/
theorem wordSum_nonneg_of_mem_finiteImageLaws {P : Type*} [PartialOrder P] [MeasurableSpace P]
    [DecidableEq P] (k : ℕ) (L : List (ℝ × List P)) (hlen : ∀ cw ∈ L, cw.2.length = k)
    (hpos : ∀ (C : Type) [Fintype C] [DecidableEq C] (F : Finset C → P), Monotone F →
      0 ≤ (L.map fun cw => cw.1 * (wordCount F cw.2 Finset.univ : ℝ)).sum)
    {ν : P → ℝ} (hν : ν ∈ finiteImageLaws P) :
    0 ≤ (L.map fun cw => cw.1 * (cw.2.map ν).prod).sum := by
  obtain ⟨m, p, f, hp, hf, rfl⟩ := exists_fullSupport_reading hν
  set lam : Fin m → ℝ := fun e => -Real.log (1 - p e) with hlam_def
  have hlam : ∀ e, 0 ≤ lam e := fun e =>
    neg_nonneg.mpr (Real.log_nonpos (by linarith [(hp e).2]) (by linarith [(hp e).1]))
  have hS := hasSum_list_sum L
    (fun cw n => cw.1 * (Real.exp (-(cw.2.length * ∑ e, lam e)) / n.factorial *
      ∑ ℓ : Fin n → Fin m, (∏ i, lam (ℓ i)) * (wordCount (cloneMap f ℓ) cw.2 univ : ℝ)))
    (fun cw => cw.1 * (cw.2.map (readingLaw p f)).prod)
    (fun cw _ => (hasSum_wordCount_cloneMap (fun e => (hp e).2) f cw.2).mul_left cw.1)
  refine hS.nonneg fun n => ?_
  have hrw : (L.map fun cw => cw.1 * (Real.exp (-(cw.2.length * ∑ e, lam e)) / n.factorial *
      ∑ ℓ : Fin n → Fin m, (∏ i, lam (ℓ i)) * (wordCount (cloneMap f ℓ) cw.2 univ : ℝ))) =
      L.map fun cw => Real.exp (-(k * ∑ e, lam e)) / n.factorial *
        ∑ ℓ : Fin n → Fin m, (∏ i, lam (ℓ i)) *
          (cw.1 * (wordCount (cloneMap f ℓ) cw.2 univ : ℝ)) := by
    refine List.map_congr_left fun cw hcw => ?_
    rw [hlen cw hcw]
    set c := Real.exp (-(k * ∑ e, lam e)) / n.factorial
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  rw [hrw, List.sum_map_mul_left, list_sum_map_finset_sum]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ => ?_)
  rw [List.sum_map_mul_left]
  exact mul_nonneg (Finset.prod_nonneg fun i _ => hlam (ℓ i))
    (hpos (Fin n) (cloneMap f ℓ) (cloneMap_monotone hf ℓ))

end PosetLaws.Mk
