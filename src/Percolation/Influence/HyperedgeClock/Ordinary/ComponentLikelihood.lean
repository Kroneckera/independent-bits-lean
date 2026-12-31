/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.HyperedgeClock.Ordinary.ComponentScan
public import Percolation.Tools.Probability.MarkedPoisson.Scale
public import Percolation.Tools.Probability.MarkedPoisson.SplitMarks
public import Percolation.Tools.Probability.MarkedPoisson.MarkAlgebra

/-!
# Changing intensity on the incident labels of a component

See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open Percolation.Influence.Clock

namespace Percolation.Influence.HyperedgeClock

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-! Work under the Palm law of one atom. The indicator of the incident set `A` is
unchanged under any insertion outside `A`, whether it is true or false. -/

variable (G : Network V E) (eqv : Setoid V) {m n : ℕ}

private abbrev scanCount (A : Finset E) (π : Fin m → E) : ℕ :=
  ∑ j, if π j ∈ A then 1 else 0

omit [Fintype E] in
private theorem scanCount_eq_card (A : Finset E) (π : Fin m → E) :
    scanCount A π = #{j | π j ∈ A} := by
  simp only [scanCount, ← sum_filter, sum_const, smul_eq_mul, mul_one]

omit [Fintype E] in
private theorem perm_occupied (π : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    occupied (π ∘ σ) = occupied π := by
  funext f
  simp only [occupied_apply, Function.comp_apply, ← σ.surjective.exists (p := fun j => π j = f)]

private noncomputable def rootPiece (e : E) (A : Finset E) (f : Finset E → ℕ → ℝ)
    (π : Fin m → E) : ℝ := by
  classical
  let ω := occupied (Fin.cons e π : Fin (m + 1) → E)
  exact if (G.members e).Nonempty ∧ edgeCompInc G eqv ω e = A then
    f (edgeCompOpen G eqv ω e) (scanCount A π + 1) else 0

private theorem rootPiece_bounds (e : E) (A : Finset E) {f : Finset E → ℕ → ℝ} {C : ℝ}
    (hf : ∀ S y, 0 ≤ f S y ∧ f S y ≤ C) (π : Fin m → E) :
    0 ≤ rootPiece G eqv e A f π ∧ rootPiece G eqv e A f π ≤ C := by
  simp only [rootPiece]
  split_ifs
  · exact hf _ _
  · exact ⟨le_rfl, (hf ∅ 0).1.trans (hf ∅ 0).2⟩

private theorem rootPiece_perm (e : E) (A : Finset E) (f : Finset E → ℕ → ℝ)
    (π : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    rootPiece G eqv e A f (π ∘ σ) = rootPiece G eqv e A f π := by
  have ho : occupied (Fin.cons e (π ∘ σ) : Fin (m + 1) → E) =
      occupied (Fin.cons e π : Fin (m + 1) → E) := by
    funext x
    simp only [occupied_apply, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ,
      Function.comp_apply, ← σ.surjective.exists (p := fun j => π j = x)]
  have hc : scanCount A (π ∘ σ) = scanCount A π :=
    Equiv.sum_comp σ (fun j => if π j ∈ A then (1 : ℕ) else 0)
  simp only [rootPiece, ho, hc]

omit [Fintype E] in
private theorem root_append_occ (e : E) (π : Fin m → E) (ρ : Fin n → E) (x : E) :
    occupied (Fin.cons e (Fin.append π ρ) : Fin (m + n + 1) → E) x = true ↔
      occupied (Fin.cons e π : Fin (m + 1) → E) x = true ∨ occupied ρ x = true := by
  simp only [occupied_apply, decide_eq_true_eq, Fin.exists_fin_succ, Fin.cons_zero,
    Fin.cons_succ, or_assoc]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.addCases (fun j hj => .inl ⟨j, ?_⟩) (fun j hj => .inr ⟨j, ?_⟩) i
    · rwa [Fin.append_left] at hj
    · rwa [Fin.append_right] at hj
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd n j, Fin.append_left _ _ _⟩
    · exact ⟨Fin.natAdd m j, Fin.append_right _ _ _⟩

private theorem rootPiece_append (e : E) (A : Finset E) (f : Finset E → ℕ → ℝ)
    (π : Fin m → E) (ρ : Fin n → E) (hρ : ∀ j, ρ j ∉ A) :
    rootPiece G eqv e A f (Fin.append π ρ) = rootPiece G eqv e A f π := by
  let ω := occupied (Fin.cons e (Fin.append π ρ) : Fin (m + n + 1) → E)
  let η := occupied (Fin.cons e π : Fin (m + 1) → E)
  have le : η ≤ ω := fun x => Bool.le_iff_imp.mpr fun hx =>
    (root_append_occ e π ρ x).mpr (.inl hx)
  have agree : ∀ x ∈ A, ω x = η x := by
    intro x hx
    have hn : ¬occupied ρ x = true := by
      rw [occupied_apply, decide_eq_true_eq]
      rintro ⟨j, rfl⟩
      exact hρ j hx
    exact Bool.eq_iff_iff.mpr ((root_append_occ e π ρ x).trans (or_iff_left hn))
  have cmp : edgeCompInc G eqv η e ⊆ A →
      edgeCompInc G eqv ω e = edgeCompInc G eqv η e := fun h =>
    edgeCompInc_congr G eqv le fun x hx => agree x (h hx)
  have iffA : edgeCompInc G eqv ω e = A ↔ edgeCompInc G eqv η e = A := by
    constructor
    · intro h
      exact (cmp ((edgeCompInc_mono G eqv le e).trans h.subset)).symm.trans h
    · intro h
      exact (cmp h.subset).trans h
  have hc : scanCount A (Fin.append π ρ) = scanCount A π := by
    unfold scanCount
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hρ, ite_false, sum_const_zero, add_zero]
  simp only [rootPiece, hc]
  change (if (G.members e).Nonempty ∧ edgeCompInc G eqv ω e = A then
    f (edgeCompOpen G eqv ω e) (scanCount A π + 1) else 0) =
    if (G.members e).Nonempty ∧ edgeCompInc G eqv η e = A then
      f (edgeCompOpen G eqv η e) (scanCount A π + 1) else 0
  by_cases h : edgeCompInc G eqv η e = A
  · have heq : edgeCompOpen G eqv ω e = edgeCompOpen G eqv η e := by
      ext x
      simp only [mem_edgeCompOpen, ← mem_edgeCompInc, iffA.mpr h, h]
      exact and_congr_left fun hx => by rw [agree x hx]
    simp only [iffA, heq]
  · simp only [iffA, h, and_false, ite_false]

/-! The mixed rate scales only the incident labels. Splitting off atoms on the
complement gives uniform thinning for this particular summand. -/

private noncomputable def scanRate (r : E → ℝ) (A : Finset E) (t : ℝ) (x : E) : ℝ :=
  if x ∈ A then (1 - t) * r x else r x

variable {r : E → ℝ} {t : ℝ} {f : Finset E → ℕ → ℝ} {C : ℝ}

private theorem rootPiece_restrict (hr : ∀ x, 0 ≤ r x) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (e : E) (A : Finset E) (hf : ∀ S y, 0 ≤ f S y ∧ f S y ≤ C) :
    markedPoissonExp (scanRate r A t) (fun _ π _ _ => rootPiece G eqv e A f π) =
      markedPoissonExp (fun x => (1 - t) * r x) (fun _ π _ _ => rootPiece G eqv e A f π) := by
  let d : E → ℝ := fun x => if x ∈ A then 0 else t
  have hq : ∀ x, 0 ≤ scanRate r A t x := fun x => by
    unfold scanRate
    split_ifs
    · exact mul_nonneg (sub_nonneg.mpr ht.2) (hr _)
    · exact hr _
  have hd : ∀ x, 0 ≤ d x ∧ d x ≤ 1 := fun x => by
    unfold d
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ht
  have hs := markedPoissonExp_split_marks hq hd (fun _ π _ _ => rootPiece G eqv e A f π)
    (C := C) (fun m π _ _ => by
      have h := rootPiece_bounds G eqv e A hf π
      exact ⟨h.1, h.2.trans (le_mul_of_one_le_right (h.1.trans h.2) (by simp))⟩)
    (fun _ σ π _ _ => rootPiece_perm G eqv e A f π σ) (fun _ _ => aestronglyMeasurable_const)
  have hrate : (fun x => (1 - d x) * scanRate r A t x) = fun x => (1 - t) * r x := by
    funext x
    by_cases hx : x ∈ A <;> simp [d, scanRate, hx]
  rw [hs, hrate]
  congr 1
  funext m π _ _
  let q := fun x => d x * scanRate r A t x
  refine Eq.trans ?_ (markedPoissonExp_const q (rootPiece G eqv e A f π))
  refine markedPoissonExp_markFree_congr q (fun x => mul_nonneg (hd x).1 (hq x))
    (F := fun _ ρ => rootPiece G eqv e A f (Fin.append π ρ))
    (G := fun _ _ => rootPiece G eqv e A f π) (fun _ ρ hρ => ?_)
  refine rootPiece_append G eqv e A f π ρ fun j hj => ?_
  simpa [q, d, hj] using hρ j

private theorem scanRate_sum (r : E → ℝ) (A : Finset E) (t : ℝ) :
    ∑ x, scanRate r A t x = (∑ x, r x) - t * ∑ x ∈ A, r x := by
  have h : ∀ x, scanRate r A t x = r x - (if x ∈ A then t * r x else 0) := by
    intro x
    by_cases hx : x ∈ A <;> simp [scanRate, hx, sub_mul]
  simp only [h, sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]

private theorem rootPiece_tilt (r : E → ℝ) (t : ℝ) (e : E) (A : Finset E)
    (f : Finset E → ℕ → ℝ) :
    markedPoissonExp (scanRate r A t) (fun _ π _ _ => rootPiece G eqv e A f π) =
      markedPoissonExp r (fun _ π _ _ =>
        Real.exp (t * ∑ x ∈ A, r x) * (1 - t) ^ scanCount A π * rootPiece G eqv e A f π) := by
  unfold markedPoissonExp
  refine tsum_congr fun m => ?_
  rw [split_poissonTerm_free, split_poissonTerm_free, scanRate_sum, neg_sub, sub_eq_add_neg,
    Real.exp_add]
  simp only [mul_sum]
  refine sum_congr rfl fun π _ => ?_
  have hprod : ∏ j, scanRate r A t (π j) = (1 - t) ^ scanCount A π * ∏ j, r (π j) := by
    rw [scanCount, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by unfold scanRate; split_ifs <;> simp
  rw [hprod]
  ring

/-! Reassemble a sum over atoms, keeping the incident set as a parameter of the test. -/

private noncomputable def scanPay (F : Finset E → Finset E → ℕ → ℝ)
    (π : Fin m → E) (k : Fin m) : ℝ :=
  if (G.members (π k)).Nonempty then
    F (edgeCompInc G eqv (occupied π) (π k)) (edgeCompOpen G eqv (occupied π) (π k))
      (edgeCompMass G eqv π k) else 0

private theorem scanPay_perm (F : Finset E → Finset E → ℕ → ℝ)
    (π : Fin m → E) (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    scanPay G eqv F (π ∘ σ) (σ.symm k) = scanPay G eqv F π k := by
  have hc : ∀ A, scanCount A (fun j => π (σ j)) = scanCount A π := fun A =>
    Equiv.sum_comp σ (fun j => if π j ∈ A then (1 : ℕ) else 0)
  simp only [scanPay, edgeCompMass_eq_card, ← scanCount_eq_card, hc, perm_occupied,
    Function.comp_apply, Equiv.apply_symm_apply]

private theorem scanPay_insert (F : Finset E → Finset E → ℕ → ℝ) (π : Fin m → E) (e : E) :
    scanPay G eqv F (Fin.cons e π) 0 = ∑ A : Finset E, rootPiece G eqv e A (F A) π := by
  let ω := occupied (Fin.cons e π : Fin (m + 1) → E)
  let A := edgeCompInc G eqv ω e
  rw [sum_eq_single A]
  · by_cases h : (G.members e).Nonempty
    · obtain ⟨x, hx⟩ := h
      have he : e ∈ A := (mem_edgeCompInc G eqv _ _ _).mpr ⟨x, hx, x, hx, Setoid.refl' _ _⟩
      have hc : scanCount A (Fin.cons e π) = scanCount A π + 1 := by
        rw [scanCount, Fin.sum_univ_succ, Fin.cons_zero, ite_eq_left he, add_comm]
        simp only [Fin.cons_succ, scanCount]
      simp only [scanPay, edgeCompMass_eq_card, ← scanCount_eq_card, Fin.cons_zero,
        rootPiece, and_true, A, ω] at hc ⊢
      rw [hc]
    · simp only [scanPay, rootPiece, Fin.cons_zero, h, false_and, ite_false]
  · intro B _ hB
    simp only [rootPiece]
    exact ite_eq_right (fun h => hB h.2.symm)
  · exact fun h => False.elim (h (mem_univ _))

private theorem scanPay_palm (hr : ∀ e, 0 ≤ r e) (F : Finset E → Finset E → ℕ → ℝ)
    (hF : ∀ A S y, 0 ≤ F A S y ∧ F A S y ≤ C) :
    markedPoissonExp r (fun m π _ _ => ∑ k : Fin m, scanPay G eqv F π k) =
      ∑ e, r e * ∑ A : Finset E,
        markedPoissonExp r (fun _ π _ _ => rootPiece G eqv e A (F A) π) := by
  have hp := markedPoissonExp_palm hr (fun _ π _ _ k => scanPay G eqv F π k) (C := C)
    (fun _ π _ _ k => by
      unfold scanPay
      split_ifs
      · exact hF _ _ _
      · exact ⟨le_rfl, (hF ∅ ∅ 0).1.trans (hF ∅ ∅ 0).2⟩)
    (fun _ σ π _ _ k => scanPay_perm G eqv F π σ k) (fun _ _ _ => aestronglyMeasurable_const)
  rw [hp]
  refine sum_congr rfl fun e _ => congrArg (r e * ·) ?_
  simp only [scanPay_insert, integral_const, probReal_univ, one_smul]
  exact markedPoissonExp_sum_s hr univ (C := C)
    (f := fun A _ π _ => rootPiece G eqv e A (F A) π)
    (fun A _ _ π _ => by
      have h := rootPiece_bounds G eqv e A (hF A) π
      rw [abs_of_nonneg h.1]
      exact h.2) (fun _ _ _ _ => measurable_const)

private noncomputable def tiltPay (r : E → ℝ) (t : ℝ) (f : Finset E → ℕ → ℝ)
    (A S : Finset E) (y : ℕ) : ℝ :=
  Real.exp (t * ∑ x ∈ A, r x) * (1 - t) ^ y * f S y

omit [DecidableEq E] in
private theorem tiltPay_bounds (hr : ∀ e, 0 ≤ r e) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ S y, 0 ≤ f S y ∧ f S y ≤ C) (A S : Finset E) (y : ℕ) :
    0 ≤ tiltPay r t f A S y ∧ tiltPay r t f A S y ≤ Real.exp (t * ∑ x, r x) * C := by
  have hp := pow_nonneg (sub_nonneg.mpr ht.2) y
  have hpow := pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1) (n := y)
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sum_le_univ_sum_of_nonneg (s := A) hr) ht.1)
  exact ⟨mul_nonneg (mul_nonneg (Real.exp_pos _).le hp) (hf S y).1,
    mul_le_mul ((mul_le_of_le_one_right (Real.exp_pos _).le hpow).trans he)
      (hf S y).2 (hf S y).1 (Real.exp_pos _).le⟩

private theorem rootPiece_change (hr : ∀ x, 0 ≤ r x) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ S y, 0 ≤ f S y ∧ f S y ≤ C) (e : E) (A : Finset E) :
    (1 - t) * markedPoissonExp (fun x => (1 - t) * r x)
        (fun _ π _ _ => rootPiece G eqv e A f π) =
      markedPoissonExp r (fun _ π _ _ => rootPiece G eqv e A (tiltPay r t f A) π) := by
  rw [← rootPiece_restrict G eqv hr ht e A hf, rootPiece_tilt, ← markedPoissonExp_const_mul]
  congr 1
  funext m π _ _
  simp only [rootPiece, tiltPay, pow_succ]
  split_ifs <;> ring

/-- Changing the common intensity multiplies each atom's payment by the likelihood of
its complete scan. Empty edges are not charged. The identity includes zero rates and `t = 1`. -/
theorem markedPoissonExp_compLikelihood_eq (hr : ∀ e, 0 ≤ r e) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (f : Finset E → ℕ → ℝ) {C : ℝ} (hf : ∀ S y, 0 ≤ f S y ∧ f S y ≤ C) :
    markedPoissonExp (fun e => (1 - t) * r e) (fun m π _ _ =>
        ∑ k : Fin m, if (G.members (π k)).Nonempty then
          f (edgeCompOpen G eqv (occupied π) (π k)) (edgeCompMass G eqv π k) else 0) =
      markedPoissonExp r (fun m π _ _ =>
        ∑ k : Fin m, if (G.members (π k)).Nonempty then
          edgeCompLikelihood G eqv r π k t *
            f (edgeCompOpen G eqv (occupied π) (π k)) (edgeCompMass G eqv π k) else 0) := by
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have hq : ∀ x, 0 ≤ (1 - t) * r x := fun x => mul_nonneg (sub_nonneg.mpr ht1) (hr x)
  refine (scanPay_palm G eqv hq (fun _ => f) (fun _ => hf)).trans ?_
  refine Eq.trans ?_ (scanPay_palm G eqv hr (tiltPay r t f) (tiltPay_bounds hr ht hf)).symm
  refine sum_congr rfl fun e _ => ?_
  rw [mul_comm (1 - t), mul_assoc, mul_sum]
  exact congrArg (r e * ·) (sum_congr rfl fun A _ => rootPiece_change G eqv hr ht hf e A)

/-- The expected sum of scan likelihoods is at most the thinned total rate. -/
theorem markedPoissonExp_sum_edgeCompLikelihood_le (hr : ∀ e, 0 ≤ r e) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    markedPoissonExp r (fun m π _ _ =>
        ∑ k : Fin m, if (G.members (π k)).Nonempty then
          edgeCompLikelihood G eqv r π k u else 0) ≤ (1 - u) * ∑ e, r e := by
  have h := markedPoissonExp_compLikelihood_eq G eqv hr hu0 hu1 (fun _ _ => 1)
    (C := 1) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
  simp only [mul_one] at h
  rw [← h]
  let q := fun x => (1 - u) * r x
  have hq : ∀ x, 0 ≤ q x := fun x => mul_nonneg (sub_nonneg.mpr hu1) (hr x)
  have hp := markedPoissonExp_palm hq
    (fun _ π _ _ k => if (G.members (π k)).Nonempty then (1 : ℝ) else 0)
    (C := 1) (fun _ _ _ _ _ => by split_ifs <;> simp)
    (fun _ σ π _ _ k => by simp) (fun _ _ _ => aestronglyMeasurable_const)
  rw [hp, mul_sum]
  refine sum_le_sum fun x _ => mul_le_of_le_one_right (hq x) ?_
  simp only [Fin.cons_zero, markedPoissonExp_const]
  split_ifs <;> simp

end Percolation.Influence.HyperedgeClock
