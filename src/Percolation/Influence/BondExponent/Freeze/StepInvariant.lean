/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Freeze.Measurable

/-!
# Replacing the hidden bits one at a time

On a set `S` use fresh bits at the residual rates. Elsewhere keep the actual occupancy.
Both are joined with the exposed bits. For the empty set this gives the original word;
for the full set it gives independent completion of the disclosure. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset ProbabilityTheory

namespace Percolation.Influence.BondExponent.FreezeStep

variable {V E : Type*} [Fintype E] [DecidableEq E]
  (Ψ : (E → Bool) → (E → Bool) → ℝ)

/-- Joint test on the disclosure `X` and a completion with fresh bits on `S` and the
original occupancy `Y` off `S`. -/
noncomputable def mean (S : Finset E) (p : E → ℝ) (X Y : E → Bool) : ℝ :=
  bernExp p fun ω => Ψ X (X ⊔ S.piecewise ω Y)

/-- Expansion of the hybrid mean. -/
theorem mean_def (S : Finset E) (p : E → ℝ) (X Y : E → Bool) :
    mean Ψ S p X Y = bernExp p fun ω => Ψ X (X ⊔ S.piecewise ω Y) := rfl

/-- The empty mask retains the original occupancy. -/
theorem mean_empty (p : E → ℝ) {X Y : E → Bool} (h : X ≤ Y) :
    mean Ψ ∅ p X Y = Ψ X Y := by simp [mean, sup_eq_right.mpr h, bernExp_const]

/-- The full mask samples a fresh residual completion. -/
theorem mean_univ (p : E → ℝ) (X Y : E → Bool) :
    mean Ψ univ p X Y = bernExp p fun ω => Ψ X (X ⊔ ω) := by simp [mean]

/-- At an already disclosed edge, the mask is irrelevant. -/
theorem mean_insert_of_open (S : Finset E) (p : E → ℝ) {X : E → Bool} (Y : E → Bool)
    {e : E} (he : X e = true) : mean Ψ (insert e S) p X Y = mean Ψ S p X Y := by
  refine bernExp_congr p fun ω => congrArg (Ψ X) ?_
  funext i
  by_cases hi : i = e
  · simp [hi, he]
  · simp [piecewise, hi]

/-- At a hidden edge, integrating its actual bit at its residual bias is the same as
inserting that edge into the fresh mask. The auxiliary biases away from `e` are arbitrary. -/
theorem mean_insert {S : Finset E} {e : E} (he : e ∉ S) {p q : E → ℝ} (hq : q e = p e)
    (X Y : E → Bool) :
    (bernExp q fun η => mean Ψ S p X (Function.update Y e (η e))) =
      mean Ψ (insert e S) p X Y := by
  have hbit (b : Bool) (ω : E → Bool) :
      (insert e S).piecewise (Function.update ω e b) Y =
        S.piecewise ω (Function.update Y e b) := by
    funext i
    by_cases hi : i = e
    · simp [hi, he]
    · simp [piecewise, hi]
  rw [bernExp_split q _ e, mean_def Ψ (insert e S), bernExp_split p _ e]
  simp only [Function.update_self, bernExp_const, hq, hbit, mean_def]

variable [Fintype V] (G : Network V E) (eqv : Setoid V) (a b : V) (r : E → ℝ) (L : ℝ)

/-- Hybrid mean on a marked word at its actual residual rates. -/
noncomputable def test (S : Finset E) (w : List (E × ℝ)) : ℝ :=
  mean Ψ S (rateBias fun e => wbFreezeTime G eqv a b L w e * r e)
    (wbExposed G eqv a b L w) (wordOccupied w)

/-- Expansion in terms of the transcript and original occupancy. -/
theorem test_def (S : Finset E) (w : List (E × ℝ)) :
    test Ψ G eqv a b r L S w =
      mean Ψ S (rateBias fun e => wbFreezeTime G eqv a b L w e * r e)
        (wbExposed G eqv a b L w) (wordOccupied w) := rfl

/-- The initial hybrid test reads the actual pair of configurations. -/
@[simp] theorem test_empty (w : List (E × ℝ)) : test Ψ G eqv a b r L ∅ w =
    Ψ (wbExposed G eqv a b L w) (wordOccupied w) :=
  mean_empty Ψ _ (wbExposed_le_wordOccupied G eqv a b L w)

/-- The final hybrid test reads the conditionally completed configuration. -/
@[simp] theorem test_univ (w : List (E × ℝ)) : test Ψ G eqv a b r L univ w =
    bernExp (rateBias fun e => wbFreezeTime G eqv a b L w e * r e)
      (fun ω => Ψ (wbExposed G eqv a b L w) (wbExposed G eqv a b L w ⊔ ω)) :=
  mean_univ Ψ _ _ _

/-- The hybrid test is symmetric in the atoms. -/
theorem test_perm (S : Finset E) {w z : List (E × ℝ)} (h : w.Perm z) :
    test Ψ G eqv a b r L S w = test Ψ G eqv a b r L S z := by
  rw [test_def, test_def, wbFreezeTime_perm G eqv a b L h, wbExposed_perm G eqv a b L h,
    wordOccupied_perm h]

omit [Fintype V] in
private theorem measurable_mean (S : Finset E) (Y : E → Bool) :
    Measurable fun q : (E → ℝ) × (E → Bool) => mean Ψ S q.1 q.2 Y := by
  refine measurable_from_prod_countable_left fun X => ?_
  simp only [mean_def]
  exact (continuous_bernExp (fun ω => Ψ X (X ⊔ S.piecewise ω Y))).measurable

omit [DecidableEq E] [Fintype E] in
private theorem measurable_bias [Finite E] (w : List (E × ℝ)) {m : ℕ} (π : Fin m → E) :
    Measurable fun u : Fin m → ℝ => rateBias fun e =>
      wbFreezeTime G eqv a b L (w ++ List.ofFn fun k => (π k, u k)) e * r e := by
  refine measurable_pi_iff.mpr fun e => ?_
  simp only [rateBias_apply]
  have ht : Measurable fun u : Fin m → ℝ =>
      wbFreezeTime G eqv a b L (w ++ List.ofFn fun k => (π k, u k)) e :=
    (measurable_wbFreezeTime_append_joint G eqv a b w π e).comp
      (measurable_const.prodMk measurable_id)
  exact measurable_const.sub (ht.mul measurable_const).neg.exp

/-- The hybrid test is measurable in any appended vector of marks. -/
theorem measurable_test_append (S : Finset E) (w : List (E × ℝ)) {m : ℕ} (π : Fin m → E) :
    Measurable fun u : Fin m → ℝ =>
      test Ψ G eqv a b r L S (w ++ List.ofFn fun k => (π k, u k)) := by
  simp only [test_def, wordOccupied_append, wordOccupied_ofFn]
  have h := (measurable_mean Ψ S (fun e => wordOccupied w e || occupied π e)).comp
    ((measurable_bias G eqv a b r L w π).prodMk (measurable_wbExposed_append G eqv a b L w π))
  exact h

variable {Ψ r}

/-- Bounds on the joint test also hold for any hybrid mean. -/
theorem test_mem (hr : ∀ e, 0 ≤ r e) {B : ℝ} (hΨ : ∀ X Y, Ψ X Y ∈ Set.Icc 0 B)
    (S : Finset E) (w : List (E × ℝ)) : test Ψ G eqv a b r L S w ∈ Set.Icc 0 B := by
  have hp := isBias_rateBias (r := fun e => wbFreezeTime G eqv a b L w e * r e)
    (fun e => mul_nonneg (wbFreezeTime_nonneg G eqv a b L w e) (hr e))
  exact ⟨bernExp_nonneg hp fun _ => (hΨ _ _).1,
    (bernExp_mono hp (g := fun _ => B) (fun _ => (hΨ _ _).2)).trans_eq (bernExp_const _ _)⟩

end Percolation.Influence.BondExponent.FreezeStep
