/-
Copyright (c) 2026 Aleksandr Zimin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksandr Zimin
-/
module

public import Percolation.Influence.BondExponent.Freeze.StepInvariant
public import Percolation.Tools.Probability.MarkedPoisson.Superpose

/-!
# A one-edge Poisson split for the bond freeze

Condition on the other edges and split the selected edge at its freeze time computed without
it. A nonempty upper word forces disclosure. Otherwise the entire lower word is hidden and
its occupancy has precisely the residual bias. See `GUIDE.md` §11.6.
-/

@[expose] public section

open BernoulliCube Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Percolation.Influence.BondExponent.FreezeStep

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Network V E} {eqv : Setoid V} {a b : V} {r : E → ℝ} {L : ℝ}
  {g : List (E × ℝ) → ℝ≥0∞} {Ψ : (E → Bool) → (E → Bool) → ℝ}

/-- A finite weight measurable in the marks and determined by the past freeze times and
current disclosure, including the multiset of marks strictly above the initial cut. -/
structure Adapted (G : Network V E) (eqv : Setoid V) (a b : V) (L : ℝ)
    (g : List (E × ℝ) → ℝ≥0∞) : Prop where
  /-- Pointwise finiteness, without a uniform upper bound. -/
  finite : ∀ w, g w ≠ ⊤
  /-- Only the freeze history, the exposed bits and the unordered high marks matter. -/
  dep : ∀ w z, (∀ l ≤ L, wbFreezeTime G eqv a b l w = wbFreezeTime G eqv a b l z) →
    wbExposed G eqv a b L w = wbExposed G eqv a b L z →
    (w.filter fun p => decide (Real.exp (-L) < p.2)).Perm
      (z.filter fun p => decide (Real.exp (-L) < p.2)) → g w = g z
  /-- Measurability on a slice with a fixed prefix. -/
  measurable : ∀ (m : ℕ) (w : List (E × ℝ)) (π : Fin m → E),
    Measurable fun u : Fin m → ℝ => g (w ++ List.ofFn fun k => (π k, u k))

omit [Fintype E] [DecidableEq E] in
/-- Reordering a word preserves an adapted weight. -/
theorem Adapted.perm (hg : Adapted G eqv a b L g) {w z : List (E × ℝ)} (hp : w.Perm z) :
    g w = g z := hg.dep w z (fun l _ => wbFreezeTime_perm G eqv a b l hp)
  (wbExposed_perm G eqv a b L hp) (hp.filter _)

omit [Fintype V] [DecidableEq E] in
private theorem congr_supported (ρ : E → ℝ) {F H : List (E × ℝ) → ℝ≥0∞}
    (h : ∀ w, (∀ p ∈ w, ρ p.1 ≠ 0 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1) → F w = H w) :
    poissonLIntegral ρ F = poissonLIntegral ρ H := by
  refine poissonLIntegral_congr_ae_pos ρ fun m π hπ => ?_
  filter_upwards [ae_unitCubeMeas_mem_Ioo m] with u hu
  refine h _ fun p hp => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨hπ k, hu k⟩

omit [Fintype V] [Fintype E] in
private theorem occupied_append_single {e : E} {w z : List (E × ℝ)}
    (hw : wordOccupied w e = false) (hz : ∀ p ∈ z, p.1 = e) :
    wordOccupied (w ++ z) = Function.update (wordOccupied w) e (wordOccupied z e) := by
  rw [wordOccupied_append]
  funext i
  by_cases h : i = e
  · simp [h, hw]
  · have hi : wordOccupied z i = false := by
      refine Bool.eq_false_of_not_eq_true fun hi => ?_
      simp only [wordOccupied, decide_eq_true_eq] at hi
      obtain ⟨p, hp, rfl⟩ := hi
      exact h (hz p hp)
    simp [hi, h]

private theorem hidden_test (hg : Adapted G eqv a b L g) (r : E → ℝ)
    (Ψ : (E → Bool) → (E → Bool) → ℝ) (S : Finset E) {w : List (E × ℝ)} {e : E}
    (hw : wordOccupied w e = false) {z : List (E × ℝ)}
    (hz : ∀ p ∈ z, p.1 = e ∧ p.2 < wbFreezeTime G eqv a b L w e) :
    g (w ++ z) * ENNReal.ofReal (test Ψ G eqv a b r L S (w ++ z)) =
      g w * ENNReal.ofReal (mean Ψ S (rateBias fun f => wbFreezeTime G eqv a b L w f * r f)
        (wbExposed G eqv a b L w) (Function.update (wordOccupied w) e (wordOccupied z e))) := by
  have hz' (p) (hp : p ∈ z) : p.2 < wbFreezeTime G eqv a b L w p.1 := by
    rw [(hz p hp).1]
    exact (hz p hp).2
  have ht := fun l (hl : l ≤ L) => wbFreezeTime_append_of_frozen G eqv a b hl w z hz'
  have hx := wbExposed_append_of_frozen G eqv a b w z hz'
  have hlow : (z.filter fun p => decide (Real.exp (-L) < p.2)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun p hp h => ?_
    exact (of_decide_eq_true h).not_ge
      ((hz' p hp).le.trans (wbFreezeTime_le_exp_neg G eqv a b L w p.1))
  rw [hg.dep _ _ ht hx (by rw [List.filter_append, hlow, List.append_nil]),
    test_def, ht L le_rfl, hx,
    occupied_append_single hw (fun p hp => (hz p hp).1)]

private theorem hidden_integral (hg : Adapted G eqv a b L g) (hr : ∀ i, 0 ≤ r i)
    (hΨ : ∀ X Y, 0 ≤ Ψ X Y) {w : List (E × ℝ)} {S : Finset E} {e : E}
    (he : e ∉ S) (hw : wordOccupied w e = false) {ρ : E → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hs : ∀ i, ρ i ≠ 0 → i = e) (hc : ρ e = r e) :
    let t := wbFreezeTime G eqv a b L w e
    let I := fun (D : Finset E) => poissonLIntegral (fun i => t * ρ i) fun z =>
      let u := w ++ z.map fun p => (p.1, t * p.2)
      g u * ENNReal.ofReal (test Ψ G eqv a b r L D u)
    I S = I (insert e S) := by
  let t := wbFreezeTime G eqv a b L w e
  let p := rateBias fun i => wbFreezeTime G eqv a b L w i * r i
  let X := wbExposed G eqv a b L w
  let Y := wordOccupied w
  let q := fun i => t * ρ i
  have ht : 0 ≤ t := wbFreezeTime_nonneg G eqv a b L w e
  have hq : ∀ i, 0 ≤ q i := fun i => mul_nonneg ht (hρ i)
  have hp : IsBias p := isBias_rateBias fun i =>
    mul_nonneg (wbFreezeTime_nonneg G eqv a b L w i) (hr i)
  let J := fun (D : Finset E) => poissonLIntegral q fun z =>
    let u := w ++ z.map fun x => (x.1, t * x.2)
    g u * ENNReal.ofReal (test Ψ G eqv a b r L D u)
  have hJ (D : Finset E) : J D = g w * ENNReal.ofReal (bernExp (rateBias q) fun η =>
      mean Ψ D p X (Function.update Y e (η e))) := by
    rw [← poissonLIntegral_occupied_eq_bernExp hq
      (Ψ := fun η => mean Ψ D p X (Function.update Y e (η e)))
      (fun _ => bernExp_nonneg hp fun _ => hΨ _ _),
      ← poissonLIntegral_const_mul q (hg.finite w)]
    refine congr_supported q fun z hz => ?_
    have hlow : ∀ x ∈ z.map (fun x => (x.1, t * x.2)),
        x.1 = e ∧ x.2 < wbFreezeTime G eqv a b L w e := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hyq, _, hy1⟩ := hz y hy
      exact ⟨hs _ (right_ne_zero_of_mul hyq),
        mul_lt_of_lt_one_right (ht.lt_of_ne (left_ne_zero_of_mul hyq).symm) hy1⟩
    exact (hidden_test hg r Ψ D hw hlow).trans (by
      rw [wordOccupied_map_snd (fun _ u => t * u)])
  change J S = J (insert e S)
  have heq : rateBias q e = p e := by simp only [rateBias_apply, q, p, t, hc]
  rw [hJ, hJ, mean_insert Ψ he heq]
  have hfixed (η : E → Bool) : mean Ψ (insert e S) p X (Function.update Y e (η e)) =
      mean Ψ (insert e S) p X Y := by
    refine bernExp_congr p fun ω => congrArg (Ψ X) (congrArg (X ⊔ ·) ?_)
    funext i
    by_cases hi : i = e <;> simp [hi, piecewise]
  simp only [hfixed, bernExp_const]

private theorem single_edge (hg : Adapted G eqv a b L g) (hr : ∀ i, 0 ≤ r i)
    (hL : 0 ≤ L) (hΨ : ∀ X Y, 0 ≤ Ψ X Y) {w : List (E × ℝ)} {S : Finset E} {e : E}
    (he : e ∉ S) (hw : wordOccupied w e = false) {ρ : E → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    (hs : ∀ i, ρ i ≠ 0 → i = e) (hc : ρ e = r e) :
    (poissonLIntegral ρ fun z => g (w ++ z) *
      ENNReal.ofReal (test Ψ G eqv a b r L S (w ++ z))) =
    poissonLIntegral ρ fun z => g (w ++ z) *
      ENNReal.ofReal (test Ψ G eqv a b r L (insert e S) (w ++ z)) := by
  let t := wbFreezeTime G eqv a b L w e
  have ht : 0 ≤ t := wbFreezeTime_nonneg G eqv a b L w e
  have ht' : t ≤ 1 := (wbFreezeTime_le_exp_neg G eqv a b L w e).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL))
  let F := fun (D : Finset E) (z : List (E × ℝ)) => g (w ++ z) *
    ENNReal.ofReal (test Ψ G eqv a b r L D (w ++ z))
  have hperm (D : Finset E) (z z' : List (E × ℝ)) (hp : z.Perm z') : F D z = F D z' := by
    dsimp only [F]
    rw [hg.perm (hp.append_left w), test_perm Ψ G eqv a b r L D (hp.append_left w)]
  have hm (D : Finset E) (m : ℕ) (π : Fin m → E) :
      Measurable fun u : Fin m → ℝ => F D (List.ofFn fun k => (π k, u k)) :=
    (hg.measurable m w π).mul (measurable_test_append Ψ G eqv a b r L D w π).ennreal_ofReal
  have hsplit (D : Finset E) := poissonLIntegral_split_marks hρ (t := fun _ => t)
    (fun _ => ht) (fun _ => ht') (hperm D) (hm D)
  change poissonLIntegral ρ (F S) = poissonLIntegral ρ (F (insert e S))
  rw [hsplit, hsplit]
  refine congr_supported _ fun hi hhi => ?_
  rcases hi with _ | ⟨x, hi⟩
  · exact hidden_integral hg hr hΨ he hw hρ hs hc
  refine congr_supported _ fun lo hlo => ?_
  let z := ((x :: hi).map fun p => (p.1, t + (1 - t) * p.2)) ++
    lo.map fun p => (p.1, t * p.2)
  have hz (p) (hp : p ∈ z) : p.1 = e := by
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact hs _ (right_ne_zero_of_mul (hhi y hy).1)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact hs _ (right_ne_zero_of_mul (hlo y hy).1)
  have hu : wbExposed G eqv a b L (w ++ z) e = true := by
    refine wbExposed_append_of_ge G eqv a b w z hz ⟨(x.1, t + (1 - t) * x.2), ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_cons_self .., rfl⟩)
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht')
        (hhi x (List.mem_cons_self ..)).2.1.le)
  change F S z = F (insert e S) z
  dsimp only [F, test_def]
  rw [mean_insert_of_open Ψ S _ _ hu]

/-- Replacing one more bit by an independent residual bit preserves the weighted integral. -/
theorem integral_insert (hg : Adapted G eqv a b L g) (hr : ∀ i, 0 ≤ r i) (hL : 0 ≤ L)
    (hΨ : ∀ X Y, 0 ≤ Ψ X Y) {S : Finset E} {e : E} (he : e ∉ S) :
    (poissonLIntegral r fun w => g w * ENNReal.ofReal (test Ψ G eqv a b r L S w)) =
    poissonLIntegral r fun w => g w * ENNReal.ofReal (test Ψ G eqv a b r L (insert e S) w) := by
  let σ := fun i => if i = e then 0 else r i
  let ρ := fun i => if i = e then r i else 0
  have hσ (i) : 0 ≤ σ i := by dsimp [σ]; split <;> [exact le_rfl; exact hr i]
  have hρ (i) : 0 ≤ ρ i := by dsimp [ρ]; split <;> [exact hr i; exact le_rfl]
  have hrs : (fun i => σ i + ρ i) = r := by
    funext i
    by_cases hi : i = e <;> simp [σ, ρ, hi]
  let F := fun (D : Finset E) w => g w * ENNReal.ofReal (test Ψ G eqv a b r L D w)
  have hsplit (D : Finset E) : poissonLIntegral r (F D) =
      poissonLIntegral σ fun w => poissonLIntegral ρ fun z => F D (w ++ z) := by
    rw [← hrs]
    refine poissonLIntegral_superpose hσ hρ (fun w z hp => ?_) (fun m π => ?_)
    · dsimp only [F]
      rw [hg.perm hp, test_perm Ψ G eqv a b r L D hp]
    · exact (hg.measurable m [] π).mul
        (measurable_test_append Ψ G eqv a b r L D [] π).ennreal_ofReal
  change poissonLIntegral r (F S) = poissonLIntegral r (F (insert e S))
  rw [hsplit, hsplit]
  refine congr_supported σ fun w hw => single_edge hg hr hL hΨ he ?_ hρ ?_ (by simp [ρ])
  · refine Bool.eq_false_of_not_eq_true fun h => ?_
    simp only [wordOccupied, decide_eq_true_eq] at h
    obtain ⟨x, hx, hxe⟩ := h
    exact (hw x hx).1 (by simp [σ, hxe])
  · intro i hi
    by_contra h
    exact hi (ite_eq_right h)

end Percolation.Influence.BondExponent.FreezeStep
