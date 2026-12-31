/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import BernoulliCube.DisjointOccurrence
public import BernoulliCube.Influence

/-!
# One more way to occur

Add an independent bit of bias `y` to a system of bits, and let `A'` be the event that `A` occurs or
the new bit is `1` (`addCoord A`). If the new bit is `0`, then `A'` occurs `k + 1` times disjointly
exactly when `A` does; if it is `1`, exactly when `A` occurs `k` times disjointly. So the
probabilities of `k + 1` disjoint occurrences satisfy
`P(A' occurs k + 1 times) = (1 - y) P(A occurs k + 1 times) + y P(A occurs k times)`
(`bernProb_boxPow_addCoord`). If the root inequality `P(A^(k + 1)) ^ k ≤ P(A^k) ^ (k + 1)` fails for
`A` by a large factor, then for a suitable `y` the one for `k + 1` fails for `A'`
(`exists_mul_bernProb_boxPow_addCoord_pow_lt`).
-/

@[expose] public section

namespace BernoulliCube

open Finset

variable {ι : Type*}

/-- The event `A` or the new coordinate is open. -/
def addCoord (A : Set (ι → Bool)) : Set (ι ⊕ Unit → Bool) :=
  {x | x ∘ Sum.inl ∈ A ∨ x (Sum.inr ()) = true}

/-- Membership in `addCoord A`. -/
theorem mem_addCoord {A : Set (ι → Bool)} {x : ι ⊕ Unit → Bool} :
    x ∈ addCoord A ↔ x ∘ Sum.inl ∈ A ∨ x (Sum.inr ()) = true :=
  Iff.rfl

/-- If `A` is increasing, then so is `addCoord A`. -/
theorem isUpperSet_addCoord {A : Set (ι → Bool)} (hA : IsUpperSet A) : IsUpperSet (addCoord A) :=
  fun _ _ hxy => Or.imp (hA fun i => hxy (Sum.inl i)) (Bool.le_iff_imp.1 (hxy (Sum.inr ())))

/-- An open new coordinate is one more disjoint occurrence. -/
theorem mem_boxPow_succ_addCoord {A : Set (ι → Bool)} {k : ℕ} {x : ι ⊕ Unit → Bool}
    (hA : x ∘ Sum.inl ∈ boxPow A k) (hx : x (Sum.inr ()) = true) :
    x ∈ boxPow (addCoord A) (k + 1) := by
  obtain ⟨K, hK, h⟩ := hA
  have hdisj : ∀ a, Disjoint {Sum.inr ()} ((K a).map .inl) := fun a => by simp
  refine ⟨Fin.cons {Sum.inr ()} fun a => (K a).map .inl, fun a b => ?_, fun a => ?_⟩
  · cases a using Fin.cases <;> cases b using Fin.cases
    · exact fun hab => absurd rfl hab
    · exact fun _ => hdisj _
    · exact fun _ => (hdisj _).symm
    · exact fun hab => (disjoint_map _).2 (hK fun h => hab (congrArg _ h))
  · cases a using Fin.cases with
    | zero => exact fun y hy => Or.inr ((hy _ (mem_singleton_self _)).trans hx)
    | succ a => exact fun y hy => Or.inl (h a _ fun i hi => hy _ (mem_map_of_mem .inl hi))

/-- Where `addCoord A` occurs `k + 1` times disjointly, `A` occurs `k + 1` times disjointly, or it
occurs `k` times disjointly and the new coordinate is open. -/
theorem boxPow_succ_addCoord_subset (A : Set (ι → Bool)) (k : ℕ) :
    boxPow (addCoord A) (k + 1) ⊆ {x | x ∘ Sum.inl ∈ boxPow A (k + 1)} ∪
      {x | x ∘ Sum.inl ∈ boxPow A k ∧ x (Sum.inr ()) = true} := by
  classical
  rintro x ⟨K, hK, h⟩
  -- a certificate that does not need the new coordinate certifies `A`
  have hcert : ∀ a, (x (Sum.inr ()) = true → Sum.inr () ∉ K a) →
      Certifies A ((K a).preimage Sum.inl Sum.inl_injective.injOn) (x ∘ Sum.inl) := by
    intro a ha z hz
    have hz' := h a (Sum.elim z fun _ => x (Sum.inr ()) && decide (Sum.inr () ∈ K a)) ?_
    · refine (mem_addCoord.1 hz').resolve_right fun h1 => ?_
      rw [Sum.elim_inr, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact ha h1.1 h1.2
    · rintro (i | i) hi
      · exact hz i (mem_preimage.2 hi)
      · simp [hi]
  have hdisj : ∀ a b, a ≠ b → Disjoint ((K a).preimage Sum.inl Sum.inl_injective.injOn)
      ((K b).preimage Sum.inl Sum.inl_injective.injOn) := fun a b hab =>
    disjoint_left.2 fun i hi hi' =>
      disjoint_left.1 (hK hab) (mem_preimage.1 hi) (mem_preimage.1 hi')
  rcases Bool.eq_false_or_eq_true (x (Sum.inr ())) with hx | hx
  · -- at most one certificate contains the new coordinate
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, ∀ a ≠ a₀, Sum.inr () ∉ K a := by
      by_cases hex : ∃ a, Sum.inr () ∈ K a
      · obtain ⟨a₀, ha₀⟩ := hex
        exact ⟨a₀, fun a ha hmem => disjoint_left.1 (hK ha) hmem ha₀⟩
      · exact ⟨0, fun a _ hmem => hex ⟨a, hmem⟩⟩
    exact Or.inr ⟨⟨fun a => _, fun a b hab => hdisj (a₀.succAbove a) (a₀.succAbove b)
      (a₀.succAbove_right_injective.ne hab), fun a => hcert _ fun _ => ha₀ _ (a₀.succAbove_ne a)⟩,
      hx⟩
  · exact Or.inl ⟨_, fun a b hab => hdisj a b hab, fun a => hcert a fun h => by simp [hx] at h⟩

/-- With the new coordinate open, `addCoord A` occurs `k + 1` times disjointly exactly when `A`
occurs `k` times disjointly. -/
theorem sumElim_true_mem_boxPow_addCoord_iff {A : Set (ι → Bool)} {k : ℕ} {x : ι → Bool} :
    Sum.elim x (fun _ => true) ∈ boxPow (addCoord A) (k + 1) ↔ x ∈ boxPow A k :=
  ⟨fun h => (boxPow_succ_addCoord_subset A k h).elim (fun h => boxPow_antitone A k.le_succ h)
    fun h => h.1, fun h => mem_boxPow_succ_addCoord h rfl⟩

/-- With the new coordinate closed, `addCoord A` occurs `k + 1` times disjointly exactly when `A`
does. -/
theorem sumElim_false_mem_boxPow_addCoord_iff {A : Set (ι → Bool)} {k : ℕ} {x : ι → Bool} :
    Sum.elim x (fun _ => false) ∈ boxPow (addCoord A) (k + 1) ↔ x ∈ boxPow A (k + 1) := by
  refine ⟨fun h => (boxPow_succ_addCoord_subset A k h).resolve_right fun h => ?_, ?_⟩
  · exact Bool.false_ne_true h.2
  · rintro ⟨K, hK, h⟩
    exact ⟨fun a => (K a).map .inl, fun a b hab => (disjoint_map _).2 (hK hab),
      fun a y hy => .inl (h a _ fun i hi => hy _ (mem_map_of_mem .inl hi))⟩

variable [Fintype ι] [DecidableEq ι]

/-- **One more way to occur.** With an additional independent bit of bias `y`, the event that `A`
occurs or the new bit is `1` occurs `k + 1` times disjointly with probability
`(1 - y) P(A^(k + 1)) + y P(A^k)`, where `A^k` is the `k`-fold disjoint occurrence of `A`. -/
theorem bernProb_boxPow_addCoord (p : ι → ℝ) (y : ℝ) (A : Set (ι → Bool)) (k : ℕ) :
    bernProb (Sum.elim p fun _ => y) (boxPow (addCoord A) (k + 1)) =
      (1 - y) * bernProb p (boxPow A (k + 1)) + y * bernProb p (boxPow A k) := by
  rw [bernProb_sumElim_unique, add_comm]
  simp only [sumElim_true_mem_boxPow_addCoord_iff, sumElim_false_mem_boxPow_addCoord_iff,
    Set.ofPred_mem_eq]

/-- **From `k` to `k + 1`.** If the root inequality between `k` and `k + 1` occurrences of `A` fails
by the factor `C * 2 ^ (k + 2)`, then the one between `k + 1` and `k + 2` occurrences of
`addCoord A` fails by the factor `C`, for a suitable bias of the new coordinate. -/
theorem exists_mul_bernProb_boxPow_addCoord_pow_lt {p : ι → ℝ} (hp : IsBias p)
    {A : Set (ι → Bool)} {k : ℕ} (hk : k ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (h : C * 2 ^ (k + 2) * bernProb p (boxPow A k) ^ (k + 1) < bernProb p (boxPow A (k + 1)) ^ k) :
    ∃ y ∈ Set.Icc (0 : ℝ) 1,
      C * bernProb (Sum.elim p fun _ => y) (boxPow (addCoord A) (k + 1)) ^ (k + 2) <
        bernProb (Sum.elim p fun _ => y) (boxPow (addCoord A) (k + 2)) ^ (k + 1) := by
  set a := bernProb p (boxPow A k)
  set b := bernProb p (boxPow A (k + 1))
  have ha0 : 0 ≤ a := bernProb_nonneg hp _
  have hb : 0 < b := (bernProb_nonneg hp _).lt_of_ne' fun hb0 => by
    rw [show b = 0 from hb0, zero_pow hk] at h
    exact absurd h (not_lt.2 (by positivity))
  have hba : b ≤ a := bernProb_mono hp (boxPow_antitone A k.le_succ)
  have ha : 0 < a := hb.trans_le hba
  have hy : b / a ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one ha).2 hba⟩
  refine ⟨b / a, hy, ?_⟩
  have hbias : IsBias (Sum.elim p fun _ : Unit => b / a) := hp.sumElim fun _ => hy
  have hup : bernProb (Sum.elim p fun _ => b / a) (boxPow (addCoord A) (k + 1)) ≤ 2 * b := by
    rw [bernProb_boxPow_addCoord, div_mul_cancel₀ b ha.ne', two_mul]
    exact add_le_add_left (mul_le_of_le_one_left hb.le (sub_le_self 1 hy.1)) b
  have hlow : b / a * b ≤ bernProb (Sum.elim p fun _ => b / a) (boxPow (addCoord A) (k + 2)) := by
    rw [bernProb_boxPow_addCoord]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.2 hy.2) (bernProb_nonneg hp _))
  calc _ ≤ C * (2 * b) ^ (k + 2) := by
        gcongr
        exact bernProb_nonneg hbias _
    _ = C * 2 ^ (k + 2) * a ^ (k + 1) * (b ^ (k + 2) / a ^ (k + 1)) := by
        rw [mul_pow]
        field_simp
    _ < b ^ k * (b ^ (k + 2) / a ^ (k + 1)) := by gcongr
    _ = (b / a * b) ^ (k + 1) := by
        rw [div_mul_eq_mul_div, div_pow]
        ring
    _ ≤ _ := by gcongr

end BernoulliCube
